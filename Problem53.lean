/-
  Complete Affirmative Resolution of Problem 5.3 (S. G. Bershadsky, S. I. Kublanovsky)
  from The Lyapin's Notebook (arXiv:2604.04763):

  Theorem: Every periodic commutative semigroup is embeddable into the power semigroup
  over a periodic Abelian group.

  Standalone Lean 4 (v4.36.0) formalization, Init-only (zero external imports).
-/

namespace LyapinProblem53

/-! ## Section 1: Basic Nat utilities and Periodic Commutative Semigroups -/

/-- Auxiliary well-founded descent to find the least `Nat` satisfying `P`. -/
noncomputable def natFindAux (P : Nat → Prop) : (n : Nat) → P n → Nat :=
  fun n _hn =>
    haveI := Classical.propDecidable
    if hlt : ∃ m, m < n ∧ P m then
      natFindAux P (Classical.choose hlt) (Classical.choose_spec hlt).2
    else
      n
termination_by n => n
decreasing_by exact (Classical.choose_spec hlt).1

theorem natFindAux_spec (P : Nat → Prop) (n : Nat) (hn : P n) : P (natFindAux P n hn) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    unfold natFindAux
    split
    · next hlt => exact ih _ (Classical.choose_spec hlt).1 (Classical.choose_spec hlt).2
    · exact hn

theorem natFindAux_min (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∀ m, P m → natFindAux P n hn ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m hm
    unfold natFindAux
    split
    · next hlt => exact ih _ (Classical.choose_spec hlt).1 (Classical.choose_spec hlt).2 m hm
    · next hlt =>
      by_cases hgt : m < n
      · exact False.elim (hlt ⟨m, hgt, hm⟩)
      · omega

/-- Minimal witness of a nonempty predicate on `Nat` (classical). -/
noncomputable def natFind {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  natFindAux P (Classical.choose h) (Classical.choose_spec h)

theorem natFind_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natFind h) :=
  natFindAux_spec P _ _

theorem natFind_min {P : Nat → Prop} (h : ∃ n, P n) : ∀ m, P m → natFind h ≤ m :=
  natFindAux_min P _ _

/-- Factorial on `Nat`. -/
def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 1 ≤ fact n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    unfold fact
    calc 1 = 1 * 1 := rfl
      _ ≤ (n + 1) * fact n := Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero =>
    have : k = 0 := Nat.eq_zero_of_le_zero hkn
    omega
  | succ n ih =>
    unfold fact
    cases Nat.eq_or_lt_of_le hkn with
    | inl heq =>
      subst heq
      exact ⟨fact n, rfl⟩
    | inr hlt =>
      have hle : k ≤ n := Nat.le_of_lt_succ hlt
      obtain ⟨q, hq⟩ := ih hle
      exact ⟨(n + 1) * q, by rw [hq]; exact Nat.mul_left_comm (n + 1) k q⟩

/-- A commutative semigroup on type `α`. -/
structure CommSemigroup (α : Type u) where
  mul : α → α → α
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : α, mul a b = mul b a

/-- 1-indexed positive powers: `pow S s n` represents `s^(n + 1)`. -/
def CommSemigroup.pow {α : Type u} (S : CommSemigroup α) (s : α) : Nat → α
  | 0 => s
  | n + 1 => S.mul (S.pow s n) s

theorem CommSemigroup.pow_add {α : Type u} (S : CommSemigroup α) (s : α) (a b : Nat) :
    S.mul (S.pow s a) (S.pow s b) = S.pow s (a + b + 1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hidx : a + b + 1 + 1 = a + (b + 1) + 1 := by omega
    calc S.mul (S.pow s a) (S.mul (S.pow s b) s)
      _ = S.mul (S.mul (S.pow s a) (S.pow s b)) s := (S.mul_assoc _ _ _).symm
      _ = S.mul (S.pow s (a + b + 1)) s := by rw [ih]
      _ = S.pow s (a + b + 1 + 1) := rfl
      _ = S.pow s (a + (b + 1) + 1) := by rw [hidx]

theorem CommSemigroup.pow_mul_distrib {α : Type u} (S : CommSemigroup α) (a b : α) (n : Nat) :
    S.pow (S.mul a b) n = S.mul (S.pow a n) (S.pow b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change S.mul (S.pow (S.mul a b) n) (S.mul a b) =
      S.mul (S.mul (S.pow a n) a) (S.mul (S.pow b n) b)
    rw [ih]
    calc S.mul (S.mul (S.pow a n) (S.pow b n)) (S.mul a b)
      _ = S.mul (S.pow a n) (S.mul (S.pow b n) (S.mul a b)) := S.mul_assoc _ _ _
      _ = S.mul (S.pow a n) (S.mul (S.mul (S.pow b n) a) b) := by rw [S.mul_assoc (S.pow b n) a b]
      _ = S.mul (S.pow a n) (S.mul (S.mul a (S.pow b n)) b) := by rw [S.mul_comm (S.pow b n) a]
      _ = S.mul (S.pow a n) (S.mul a (S.mul (S.pow b n) b)) := by rw [S.mul_assoc a (S.pow b n) b]
      _ = S.mul (S.mul (S.pow a n) a) (S.mul (S.pow b n) b) := (S.mul_assoc _ _ _).symm

theorem CommSemigroup.pow_idem {α : Type u} (S : CommSemigroup α) {e : α}
    (he : S.mul e e = e) (n : Nat) : S.pow e n = e := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [CommSemigroup.pow, ih, he]

theorem CommSemigroup.pow_pow {α : Type u} (S : CommSemigroup α) (s : α) (a b : Nat) :
    S.pow (S.pow s a) b = S.pow s ((a + 1) * (b + 1) - 1) := by
  induction b with
  | zero =>
    simp only [CommSemigroup.pow]
    have h : (a + 1) * (0 + 1) - 1 = a := by omega
    rw [h]
  | succ b ih =>
    simp only [CommSemigroup.pow, ih]
    rw [S.pow_add]
    have h : (a + 1) * (b + 1) - 1 + a + 1 = (a + 1) * (b + 1 + 1) - 1 := by
      have h1 : 1 ≤ (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
      have h2 : (a + 1) * (b + 1 + 1) = (a + 1) * (b + 1) + (a + 1) := Nat.mul_succ (a + 1) (b + 1)
      omega
    rw [h]

/-- A commutative semigroup is periodic if every element satisfies `s^(m+d+2) = s^(m+1)` for some `m, d`. -/
def CommSemigroup.IsPeriodic {α : Type u} (S : CommSemigroup α) : Prop :=
  ∀ s : α, ∃ m d : Nat, S.pow s (m + d + 1) = S.pow s m

theorem CommSemigroup.pow_periodic_shift {α : Type u} (S : CommSemigroup α) {s : α} {m d : Nat}
    (h : S.pow s (m + d + 1) = S.pow s m) :
    ∀ k : Nat, S.pow s (m + k + d + 1) = S.pow s (m + k) := by
  intro k
  induction k with
  | zero => exact h
  | succ k ih =>
    have h1 : m + (k + 1) + d + 1 = (m + k + d + 1) + 1 := by omega
    have h2 : m + (k + 1) = (m + k) + 1 := by omega
    rw [h1, h2]
    exact congrArg (fun x => S.mul x s) ih

theorem CommSemigroup.pow_periodic_mul {α : Type u} (S : CommSemigroup α) {s : α} {m d : Nat}
    (h : S.pow s (m + d + 1) = S.pow s m) :
    ∀ q k : Nat, S.pow s (m + k + q * (d + 1)) = S.pow s (m + k) := by
  intro q
  induction q with
  | zero => intro k; simp
  | succ q ih =>
    intro k
    have h1 : m + k + (q + 1) * (d + 1) = m + (k + q * (d + 1)) + d + 1 := by
      rw [Nat.succ_mul]; omega
    rw [h1, S.pow_periodic_shift h (k + q * (d + 1))]
    have h2 : m + (k + q * (d + 1)) = m + k + q * (d + 1) := by omega
    rw [h2, ih k]

theorem CommSemigroup.exists_idem_pow {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    ∃ k : Nat, S.mul (S.pow s k) (S.pow s k) = S.pow s k := by
  obtain ⟨m, d, hmd⟩ := hP s
  let q := (m + 1) * (d + 1)
  have hq : m + 1 ≤ q := by
    calc m + 1 = (m + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (m + 1) * (d + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le d))
  refine ⟨q - 1, ?_⟩
  rw [S.pow_add]
  have h1 : q - 1 + (q - 1) + 1 = m + (q - 1 - m) + (m + 1) * (d + 1) := by omega
  have h2 : q - 1 = m + (q - 1 - m) := by omega
  rw [h1, S.pow_periodic_mul hmd (m + 1) (q - 1 - m), ← h2]

theorem CommSemigroup.idem_pow_unique {α : Type u} (S : CommSemigroup α) {s : α} {a b : Nat}
    (ha : S.mul (S.pow s a) (S.pow s a) = S.pow s a)
    (hb : S.mul (S.pow s b) (S.pow s b) = S.pow s b) :
    S.pow s a = S.pow s b := by
  calc S.pow s a
    _ = S.pow (S.pow s a) b := (S.pow_idem ha b).symm
    _ = S.pow s ((a + 1) * (b + 1) - 1) := S.pow_pow s a b
    _ = S.pow s ((b + 1) * (a + 1) - 1) := by rw [Nat.mul_comm]
    _ = S.pow (S.pow s b) a := (S.pow_pow s b a).symm
    _ = S.pow s b := S.pow_idem hb a

/-- The unique idempotent power `e(s)` of `s` in a periodic commutative semigroup. -/
noncomputable def CommSemigroup.idem {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) : α :=
  S.pow s (Classical.choose (S.exists_idem_pow hP s))

theorem CommSemigroup.idem_idem {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    S.mul (S.idem hP s) (S.idem hP s) = S.idem hP s :=
  Classical.choose_spec (S.exists_idem_pow hP s)

theorem CommSemigroup.idem_eq_of_pow_idem {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    {s : α} {k : Nat} (hk : S.mul (S.pow s k) (S.pow s k) = S.pow s k) :
    S.idem hP s = S.pow s k :=
  S.idem_pow_unique (S.idem_idem hP s) hk

theorem CommSemigroup.idem_of_is_idem {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    {e : α} (he : S.mul e e = e) : S.idem hP e = e :=
  S.idem_eq_of_pow_idem hP (k := 0) he

theorem CommSemigroup.idem_mul {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (a b : α) :
    S.idem hP (S.mul a b) = S.mul (S.idem hP a) (S.idem hP b) := by
  let ka := Classical.choose (S.exists_idem_pow hP a)
  let kb := Classical.choose (S.exists_idem_pow hP b)
  let k := (ka + 1) * (kb + 1) - 1
  have hpa : S.pow a k = S.idem hP a := by
    have : S.pow a k = S.pow (S.pow a ka) kb := (S.pow_pow a ka kb).symm
    rw [this]; exact S.pow_idem (S.idem_idem hP a) kb
  have hpb : S.pow b k = S.idem hP b := by
    have hk : k = (kb + 1) * (ka + 1) - 1 := by simp only [k, Nat.mul_comm]
    have : S.pow b k = S.pow (S.pow b kb) ka := by rw [hk]; exact (S.pow_pow b kb ka).symm
    rw [this]; exact S.pow_idem (S.idem_idem hP b) ka
  have hmul : S.pow (S.mul a b) k = S.mul (S.idem hP a) (S.idem hP b) := by
    rw [S.pow_mul_distrib, hpa, hpb]
  have hid : S.mul (S.pow (S.mul a b) k) (S.pow (S.mul a b) k) = S.pow (S.mul a b) k := by
    rw [hmul]
    calc S.mul (S.mul (S.idem hP a) (S.idem hP b)) (S.mul (S.idem hP a) (S.idem hP b))
      _ = S.mul (S.mul (S.idem hP a) (S.idem hP a)) (S.mul (S.idem hP b) (S.idem hP b)) := by
        rw [S.mul_assoc, ← S.mul_assoc (S.idem hP b), S.mul_comm (S.idem hP b) (S.idem hP a),
            S.mul_assoc (S.idem hP a) (S.idem hP b), ← S.mul_assoc]
      _ = S.mul (S.idem hP a) (S.idem hP b) := by rw [S.idem_idem hP a, S.idem_idem hP b]
  rw [S.idem_eq_of_pow_idem hP hid, hmul]

/-- The Clifford projection `π(s) = s * e(s)`. -/
noncomputable def CommSemigroup.pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) : α :=
  S.mul s (S.idem hP s)

theorem CommSemigroup.pi_mul {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (a b : α) :
    S.pi hP (S.mul a b) = S.mul (S.pi hP a) (S.pi hP b) := by
  unfold CommSemigroup.pi
  rw [S.idem_mul]
  rw [S.mul_assoc, ← S.mul_assoc b, S.mul_comm b (S.idem hP a), S.mul_assoc (S.idem hP a) b, ← S.mul_assoc]

theorem CommSemigroup.idem_pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    S.idem hP (S.pi hP s) = S.idem hP s := by
  unfold CommSemigroup.pi
  rw [S.idem_mul, S.idem_of_is_idem hP (S.idem_idem hP s), S.idem_idem hP s]

theorem CommSemigroup.pi_pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    S.pi hP (S.pi hP s) = S.pi hP s := by
  change S.mul (S.pi hP s) (S.idem hP (S.pi hP s)) = S.pi hP s
  rw [S.idem_pi]
  unfold CommSemigroup.pi
  rw [S.mul_assoc, S.idem_idem]

/-- Minimal index `m ≥ 0` such that `s^(m+1) * e(s) = s^(m+1)`. -/
theorem CommSemigroup.exists_index {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    ∃ m : Nat, S.mul (S.pow s m) (S.idem hP s) = S.pow s m := by
  refine ⟨Classical.choose (S.exists_idem_pow hP s), ?_⟩
  exact S.idem_idem hP s

noncomputable def CommSemigroup.minIdx {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) : Nat :=
  natFind (S.exists_index hP s) + 1

theorem CommSemigroup.minIdx_pos {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    1 ≤ S.minIdx hP s := Nat.succ_le_succ (Nat.zero_le _)

theorem CommSemigroup.pow_minIdx_reg {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    S.mul (S.pow s (S.minIdx hP s - 1)) (S.idem hP s) = S.pow s (S.minIdx hP s - 1) :=
  natFind_spec (S.exists_index hP s)

theorem CommSemigroup.pow_ge_minIdx_reg {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (s : α) {k : Nat} (hk : S.minIdx hP s - 1 ≤ k) :
    S.mul (S.pow s k) (S.idem hP s) = S.pow s k := by
  cases Nat.eq_or_lt_of_le hk with
  | inl heq => rw [← heq]; exact S.pow_minIdx_reg hP s
  | inr hlt =>
    let d := k - (S.minIdx hP s - 1) - 1
    have hkd : k = (S.minIdx hP s - 1) + d + 1 := by omega
    rw [hkd, ← S.pow_add, S.mul_assoc, S.mul_comm (S.pow s d) (S.idem hP s),
        ← S.mul_assoc, S.pow_minIdx_reg hP s]

/-- Minimal group order `d ≥ 1` of `π(s)` in `G_{e(s)}`: `π(s)^d = e(s)`. -/
theorem CommSemigroup.exists_pi_ord {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    ∃ k : Nat, S.pow (S.pi hP s) k = S.idem hP s := by
  refine ⟨Classical.choose (S.exists_idem_pow hP (S.pi hP s)), ?_⟩
  have h1 : S.idem hP (S.pi hP s) = S.pow (S.pi hP s) (Classical.choose (S.exists_idem_pow hP (S.pi hP s))) := rfl
  rw [← h1, S.idem_pi]

noncomputable def CommSemigroup.minOrdG {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) : Nat :=
  natFind (S.exists_pi_ord hP s) + 1

theorem CommSemigroup.minOrdG_pos {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    1 ≤ S.minOrdG hP s := Nat.succ_le_succ (Nat.zero_le _)

theorem CommSemigroup.pow_minOrdG {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    S.pow (S.pi hP s) (S.minOrdG hP s - 1) = S.idem hP s :=
  natFind_spec (S.exists_pi_ord hP s)

/-- Abelian group structure. -/
structure AbGroup (G : Type u) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  add_left_neg : ∀ a : G, add (neg a) a = zero

def AbGroup.nsmul {G : Type u} (A : AbGroup G) : Nat → G → G
  | 0, _ => A.zero
  | n + 1, g => A.add (A.nsmul n g) g

/-- Periodic Abelian group structure. -/
structure PeriodicAbGroup (G : Type u) extends AbGroup G where
  periodic : ∀ g : G, ∃ n : Nat, 1 ≤ n ∧ toAbGroup.nsmul n g = zero

theorem AbGroup.add_zero {G : Type u} (A : AbGroup G) (a : G) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

theorem AbGroup.add_right_neg {G : Type u} (A : AbGroup G) (a : G) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem AbGroup.add_left_cancel {G : Type u} (A : AbGroup G) {a b c : G}
    (h : A.add a b = A.add a c) : b = c := by
  have := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at this
  exact this

theorem AbGroup.neg_zero {G : Type u} (A : AbGroup G) :
    A.neg A.zero = A.zero := by
  have := A.add_left_neg A.zero
  rw [A.add_zero] at this
  exact this

theorem AbGroup.neg_neg {G : Type u} (A : AbGroup G) (a : G) :
    A.neg (A.neg a) = a := by
  apply A.add_left_cancel (a := A.neg a)
  rw [A.add_right_neg, A.add_left_neg]

theorem AbGroup.neg_add {G : Type u} (A : AbGroup G) (a b : G) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  apply A.add_left_cancel (a := A.add a b)
  rw [A.add_right_neg]
  calc A.zero
    _ = A.add A.zero A.zero := (A.zero_add _).symm
    _ = A.add (A.add a (A.neg a)) (A.add b (A.neg b)) := by rw [A.add_right_neg, A.add_right_neg]
    _ = A.add (A.add a b) (A.add (A.neg a) (A.neg b)) := by
      rw [A.add_assoc, ← A.add_assoc (A.neg a), A.add_comm (A.neg a) b,
          A.add_assoc b (A.neg a), ← A.add_assoc]

theorem AbGroup.nsmul_add {G : Type u} (A : AbGroup G) (n : Nat) (a b : G) :
    A.nsmul n (A.add a b) = A.add (A.nsmul n a) (A.nsmul n b) := by
  induction n with
  | zero => exact (A.zero_add A.zero).symm
  | succ n ih =>
    simp only [AbGroup.nsmul, ih]
    rw [A.add_assoc, ← A.add_assoc (A.nsmul n b), A.add_comm (A.nsmul n b) a,
        A.add_assoc a (A.nsmul n b), ← A.add_assoc]

theorem AbGroup.nsmul_zero_elem {G : Type u} (A : AbGroup G) (n : Nat) :
    A.nsmul n A.zero = A.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [AbGroup.nsmul, ih, A.zero_add]

theorem AbGroup.nsmul_neg {G : Type u} (A : AbGroup G) (n : Nat) (a : G) :
    A.nsmul n (A.neg a) = A.neg (A.nsmul n a) := by
  induction n with
  | zero => exact A.neg_zero.symm
  | succ n ih => simp only [AbGroup.nsmul, ih, A.neg_add]

theorem AbGroup.nsmul_add_nat {G : Type u} (A : AbGroup G) (m n : Nat) (a : G) :
    A.nsmul (m + n) a = A.add (A.nsmul m a) (A.nsmul n a) := by
  induction n with
  | zero => simp [AbGroup.nsmul, A.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [AbGroup.nsmul, ih, A.add_assoc]

theorem AbGroup.nsmul_mul {G : Type u} (A : AbGroup G) (m n : Nat) (a : G) :
    A.nsmul (m * n) a = A.nsmul m (A.nsmul n a) := by
  induction m with
  | zero => simp [AbGroup.nsmul]
  | succ m ih =>
    rw [Nat.succ_mul, A.nsmul_add_nat, ih]
    rfl

theorem AbGroup.nsmul_dvd {G : Type u} (A : AbGroup G) {m n : Nat} {a : G}
    (hdvd : m ∣ n) (hm : A.nsmul m a = A.zero) : A.nsmul n a = A.zero := by
  obtain ⟨q, rfl⟩ := hdvd
  rw [Nat.mul_comm, A.nsmul_mul, hm, A.nsmul_zero_elem]

/-! ## Section 2: Group Constructions (Products, Torsion Products, Direct Sums, Clifford Group `H0`) -/

/-- Direct product of two Abelian groups. -/
def ProdAbGroup {G₁ : Type u} {G₂ : Type v} (A₁ : AbGroup G₁) (A₂ : AbGroup G₂) : AbGroup (G₁ × G₂) where
  zero := (A₁.zero, A₂.zero)
  add x y := (A₁.add x.1 y.1, A₂.add x.2 y.2)
  neg x := (A₁.neg x.1, A₂.neg x.2)
  add_assoc _ _ _ := Prod.ext (A₁.add_assoc _ _ _) (A₂.add_assoc _ _ _)
  add_comm _ _ := Prod.ext (A₁.add_comm _ _) (A₂.add_comm _ _)
  zero_add _ := Prod.ext (A₁.zero_add _) (A₂.zero_add _)
  add_left_neg _ := Prod.ext (A₁.add_left_neg _) (A₂.add_left_neg _)

theorem ProdAbGroup.nsmul_eq {G₁ : Type u} {G₂ : Type v}
    (A₁ : AbGroup G₁) (A₂ : AbGroup G₂) (n : Nat) (x : G₁ × G₂) :
    (ProdAbGroup A₁ A₂).nsmul n x = (A₁.nsmul n x.1, A₂.nsmul n x.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (A₁.add ((ProdAbGroup A₁ A₂).nsmul n x).1 x.1,
            A₂.add ((ProdAbGroup A₁ A₂).nsmul n x).2 x.2) =
           (A₁.add (A₁.nsmul n x.1) x.1, A₂.add (A₂.nsmul n x.2) x.2)
    rw [ih]

/-- Direct product of two periodic Abelian groups. -/
def ProdPeriodicAbGroup {G₁ : Type u} {G₂ : Type v}
    (A₁ : PeriodicAbGroup G₁) (A₂ : PeriodicAbGroup G₂) : PeriodicAbGroup (G₁ × G₂) where
  toAbGroup := ProdAbGroup A₁.toAbGroup A₂.toAbGroup
  periodic g := by
    obtain ⟨n₁, hn₁, h1⟩ := A₁.periodic g.1
    obtain ⟨n₂, hn₂, h2⟩ := A₂.periodic g.2
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
    rw [ProdAbGroup.nsmul_eq]
    exact Prod.ext
      (A₁.nsmul_dvd ⟨n₂, rfl⟩ h1)
      (A₂.nsmul_dvd ⟨n₁, Nat.mul_comm n₁ n₂⟩ h2)

theorem ProdPeriodicAbGroup.nsmul_eq {G₁ : Type u} {G₂ : Type v}
    (A₁ : PeriodicAbGroup G₁) (A₂ : PeriodicAbGroup G₂) (n : Nat) (x : G₁ × G₂) :
    (ProdPeriodicAbGroup A₁ A₂).nsmul n x = (A₁.nsmul n x.1, A₂.nsmul n x.2) :=
  ProdAbGroup.nsmul_eq A₁.toAbGroup A₂.toAbGroup n x

/-- Torsion subgroup of an arbitrary dependent product of periodic Abelian groups. -/
abbrev TorProd {ι : Type u} (G : ι → Type v) (A : ∀ i, PeriodicAbGroup (G i)) : Type (max u v) :=
  { f : ∀ i, G i // ∃ n : Nat, 1 ≤ n ∧ ∀ i, (A i).nsmul n (f i) = (A i).zero }

def TorProdAbGroup {ι : Type u} (G : ι → Type v) (A : ∀ i, PeriodicAbGroup (G i)) :
    AbGroup (TorProd G A) where
  zero := ⟨fun i => (A i).zero, ⟨1, Nat.le_refl 1, fun i => (A i).nsmul_zero_elem 1⟩⟩
  add f g := ⟨fun i => (A i).add (f.1 i) (g.1 i), by
    obtain ⟨n₁, hn₁, h1⟩ := f.2
    obtain ⟨n₂, hn₂, h2⟩ := g.2
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, fun i => ?_⟩
    rw [(A i).nsmul_add]
    rw [(A i).nsmul_dvd ⟨n₂, rfl⟩ (h1 i)]
    rw [(A i).nsmul_dvd ⟨n₁, Nat.mul_comm n₁ n₂⟩ (h2 i)]
    exact (A i).zero_add _⟩
  neg f := ⟨fun i => (A i).neg (f.1 i), by
    obtain ⟨n, hn, h⟩ := f.2
    refine ⟨n, hn, fun i => ?_⟩
    rw [(A i).nsmul_neg, h i, (A i).neg_zero]⟩
  add_assoc a b c := Subtype.ext (funext fun i => (A i).add_assoc _ _ _)
  add_comm a b := Subtype.ext (funext fun i => (A i).add_comm _ _)
  zero_add a := Subtype.ext (funext fun i => (A i).zero_add _)
  add_left_neg a := Subtype.ext (funext fun i => (A i).add_left_neg _)

theorem TorProdAbGroup.nsmul_val {ι : Type u} (G : ι → Type v) (A : ∀ i, PeriodicAbGroup (G i))
    (n : Nat) (f : TorProd G A) (i : ι) :
    ((TorProdAbGroup G A).nsmul n f).1 i = (A i).nsmul n (f.1 i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (A i).add (((TorProdAbGroup G A).nsmul n f).1 i) (f.1 i) = (A i).add ((A i).nsmul n (f.1 i)) (f.1 i)
    rw [ih]

def TorProdGroup {ι : Type u} (G : ι → Type v) (A : ∀ i, PeriodicAbGroup (G i)) :
    PeriodicAbGroup (TorProd G A) where
  toAbGroup := TorProdAbGroup G A
  periodic f := by
    obtain ⟨n, hn, h⟩ := f.2
    refine ⟨n, hn, Subtype.ext (funext fun i => ?_)⟩
    rw [TorProdAbGroup.nsmul_val]
    exact h i

theorem TorProdGroup.nsmul_val {ι : Type u} (G : ι → Type v) (A : ∀ i, PeriodicAbGroup (G i))
    (n : Nat) (f : TorProd G A) (i : ι) :
    ((TorProdGroup G A).nsmul n f).1 i = (A i).nsmul n (f.1 i) :=
  TorProdAbGroup.nsmul_val G A n f i

/-- Direct sum of cyclic groups `⊕_{i : I} Z / (ord i) Z` with `ord i ≥ 2`. -/
abbrev DirectSumCyclic (I : Type u) (ord : I → Nat) : Type u :=
  { f : I → Nat // (∀ i, f i < ord i) ∧ ∃ L : List I, ∀ i, f i ≠ 0 → i ∈ L }

def DirectSumCyclic.zero {I : Type u} {ord : I → Nat} (hord : ∀ i, 2 ≤ ord i) :
    DirectSumCyclic I ord :=
  ⟨fun _ => 0, fun i => Nat.lt_of_lt_of_le (Nat.zero_lt_two) (hord i), ⟨[], fun _ h => False.elim (h rfl)⟩⟩

def DirectSumCyclic.add {I : Type u} {ord : I → Nat} (hord : ∀ i, 2 ≤ ord i)
    (f g : DirectSumCyclic I ord) : DirectSumCyclic I ord :=
  ⟨fun i => (f.1 i + g.1 i) % ord i,
   fun i => Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_two) (hord i)),
   by
     obtain ⟨Lf, hLf⟩ := f.2.2
     obtain ⟨Lg, hLg⟩ := g.2.2
     refine ⟨Lf ++ Lg, fun i hi => ?_⟩
     by_cases hf : f.1 i = 0
     · by_cases hg : g.1 i = 0
       · exfalso; apply hi; dsimp only; rw [hf, hg]; exact Nat.zero_mod _
       · exact List.mem_append_right Lf (hLg i hg)
     · exact List.mem_append_left Lg (hLf i hf)⟩

def DirectSumCyclic.neg {I : Type u} {ord : I → Nat} (hord : ∀ i, 2 ≤ ord i)
    (f : DirectSumCyclic I ord) : DirectSumCyclic I ord :=
  ⟨fun i => (ord i - f.1 i) % ord i,
   fun i => Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_two) (hord i)),
   by
     obtain ⟨Lf, hLf⟩ := f.2.2
     refine ⟨Lf, fun i hi => ?_⟩
     by_cases hf : f.1 i = 0
     · exfalso; apply hi; dsimp only; rw [hf, Nat.sub_zero, Nat.mod_self]
     · exact hLf i hf⟩

def DirectSumCyclicAbGroup {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i) :
    AbGroup (DirectSumCyclic I ord) where
  zero := DirectSumCyclic.zero hord
  add := DirectSumCyclic.add hord
  neg := DirectSumCyclic.neg hord
  add_assoc a b c := by
    apply Subtype.ext; funext i
    change ((a.1 i + b.1 i) % ord i + c.1 i) % ord i = (a.1 i + (b.1 i + c.1 i) % ord i) % ord i
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Subtype.ext; funext i
    change (a.1 i + b.1 i) % ord i = (b.1 i + a.1 i) % ord i
    rw [Nat.add_comm]
  zero_add a := by
    apply Subtype.ext; funext i
    change (0 + a.1 i) % ord i = a.1 i
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt (a.2.1 i)
  add_left_neg a := by
    apply Subtype.ext; funext i
    change ((ord i - a.1 i) % ord i + a.1 i) % ord i = 0
    rw [Nat.mod_add_mod]
    have hle : a.1 i ≤ ord i := Nat.le_of_lt (a.2.1 i)
    rw [Nat.sub_add_cancel hle, Nat.mod_self]

theorem DirectSumCyclicAbGroup.nsmul_val {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i)
    (n : Nat) (f : DirectSumCyclic I ord) (i : I) :
    ((DirectSumCyclicAbGroup ord hord).nsmul n f).1 i = (n * f.1 i) % ord i := by
  induction n with
  | zero => simp [AbGroup.nsmul, DirectSumCyclicAbGroup, DirectSumCyclic.zero]
  | succ n ih =>
    change (((DirectSumCyclicAbGroup ord hord).nsmul n f).1 i + f.1 i) % ord i = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

def DirectSumCyclicGroup {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i) :
    PeriodicAbGroup (DirectSumCyclic I ord) where
  toAbGroup := DirectSumCyclicAbGroup ord hord
  periodic f := by
    obtain ⟨L, hL⟩ := f.2.2
    let P : List I → Nat := fun xs => xs.foldl (fun acc i => acc * ord i) 1
    have hP_pos : ∀ xs : List I, ∀ acc : Nat, 1 ≤ acc → 1 ≤ xs.foldl (fun a i => a * ord i) acc := by
      intro xs
      induction xs with
      | nil => intro acc hacc; exact hacc
      | cons x xs ih =>
        intro acc hacc
        exact ih (acc * ord x) (Nat.mul_pos hacc (Nat.lt_of_lt_of_le (Nat.zero_lt_two) (hord x)))
    have hP_dvd : ∀ xs : List I, ∀ acc : Nat, ∀ j, j ∈ xs → ord j ∣ xs.foldl (fun a i => a * ord i) acc := by
      intro xs
      induction xs with
      | nil => intro _ _ hj; cases hj
      | cons x xs ih =>
        intro acc j hj
        have hmul_dvd : ∀ ys : List I, ∀ a : Nat, a ∣ ys.foldl (fun u k => u * ord k) a := by
          intro ys
          induction ys with
          | nil => intro a; exact Nat.dvd_refl a
          | cons y ys ihy =>
            intro a
            exact Nat.dvd_trans ⟨ord y, rfl⟩ (ihy (a * ord y))
        cases hj with
        | head =>
          exact Nat.dvd_trans ⟨acc, Nat.mul_comm acc (ord x)⟩ (hmul_dvd xs (acc * ord x))
        | tail _ hmem =>
          exact ih (acc * ord x) j hmem
    refine ⟨P L, hP_pos L 1 (Nat.le_refl 1), ?_⟩
    apply Subtype.ext; funext i
    rw [DirectSumCyclicAbGroup.nsmul_val]
    by_cases hfi : f.1 i = 0
    · rw [hfi, Nat.mul_zero, Nat.zero_mod]; rfl
    · obtain ⟨q, hq⟩ := hP_dvd L 1 i (hL i hfi)
      change (List.foldl (fun acc i => acc * ord i) 1 L * f.1 i) % ord i = 0
      rw [hq, Nat.mul_assoc, Nat.mul_mod_right]

theorem DirectSumCyclicGroup.nsmul_val {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i)
    (n : Nat) (f : DirectSumCyclic I ord) (i : I) :
    ((DirectSumCyclicGroup ord hord).nsmul n f).1 i = (n * f.1 i) % ord i :=
  DirectSumCyclicAbGroup.nsmul_val ord hord n f i

/-- Basis vector `e_i` of order `ord i` in `DirectSumCyclic I ord`. -/
noncomputable def DirectSumCyclic.basis {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i)
    (i : I) : DirectSumCyclic I ord :=
  haveI := Classical.propDecidable
  ⟨fun j => if j = i then 1 else 0,
   fun j => by
     dsimp only
     split
     · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1) (hord j)
     · exact Nat.lt_of_lt_of_le Nat.zero_lt_two (hord j),
   ⟨[i], fun j hj => by
     by_cases hji : j = i
     · rw [hji]; exact List.Mem.head _
     · exfalso; apply hj; dsimp only; simp [hji]⟩⟩

theorem DirectSumCyclic.basis_nsmul_ord {I : Type u} (ord : I → Nat) (hord : ∀ i, 2 ≤ ord i)
    (i : I) :
    (DirectSumCyclicGroup ord hord).nsmul (ord i) (DirectSumCyclic.basis ord hord i) =
      (DirectSumCyclicGroup ord hord).zero := by
  apply Subtype.ext; funext j
  rw [DirectSumCyclicGroup.nsmul_val]
  unfold DirectSumCyclic.basis
  dsimp only
  by_cases hji : j = i
  · subst hji; simp [DirectSumCyclicGroup, DirectSumCyclicAbGroup, DirectSumCyclic.zero, Nat.mod_self]
  · simp [DirectSumCyclicGroup, DirectSumCyclicAbGroup, DirectSumCyclic.zero, hji]

/-- The cyclic group `Z / 2 Z` on `Bool`. -/
def Z2Group : PeriodicAbGroup Bool where
  zero := false
  add a b := xor a b
  neg a := a
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  add_left_neg a := by cases a <;> rfl
  periodic a := ⟨2, by omega, by cases a <;> rfl⟩

/-- Maximal subgroup `G_e` of a periodic commutative semigroup `S` at an idempotent `e`. -/
abbrev IdemSub {α : Type u} (S : CommSemigroup α) := { e : α // S.mul e e = e }

abbrev MaxSubgroup {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (e : IdemSub S) :=
  { x : α // S.idem hP x = e.1 ∧ S.mul x e.1 = x }

theorem MaxSubgroup.exists_inv {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (e : IdemSub S) (x : MaxSubgroup S hP e) :
    ∃ y : MaxSubgroup S hP e, S.mul y.1 x.1 = e.1 := by
  let k := Classical.choose (S.exists_idem_pow hP x.1)
  have hk : S.pow x.1 k = e.1 := x.2.1
  let yval := if k = 0 then e.1 else S.pow x.1 (k - 1)
  have hy_mul : S.mul yval x.1 = e.1 := by
    by_cases hk0 : k = 0
    · simp only [yval, hk0, ↓reduceIte]
      have hx_eq : x.1 = e.1 := by
        have h1 : S.pow x.1 0 = x.1 := rfl
        rw [← h1, ← hk0, hk]
      rw [hx_eq, e.2]
    · simp only [yval, hk0, ↓reduceIte]
      have : S.mul (S.pow x.1 (k - 1)) x.1 = S.pow x.1 k := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        rw [hk']; rfl
      rw [this, hk]
  have hy_idem : S.idem hP yval = e.1 := by
    by_cases hk0 : k = 0
    · simp only [yval, hk0, ↓reduceIte]
      exact S.idem_of_is_idem hP e.2
    · simp only [yval, hk0, ↓reduceIte]
      have hpow : S.pow (S.pow x.1 (k - 1)) k = e.1 := by
        rw [S.pow_pow]
        have h1 : (k - 1 + 1) * (k + 1) - 1 = (k + 1) * k - 1 := by
          rw [Nat.mul_comm]; congr 1; congr 1; omega
        rw [h1]
        have : S.pow x.1 ((k + 1) * k - 1) = S.pow (S.pow x.1 k) (k - 1) := by
          rw [S.pow_pow]
          have : k - 1 + 1 = k := by omega
          rw [this]
        rw [this, hk, S.pow_idem e.2]
      rw [S.idem_eq_of_pow_idem hP (k := k) (by rw [hpow, e.2]), hpow]
  have hy_reg : S.mul yval e.1 = yval := by
    by_cases hk0 : k = 0
    · simp only [yval, hk0, ↓reduceIte]; exact e.2
    · simp only [yval, hk0, ↓reduceIte]
      have : ∀ m, S.mul (S.pow x.1 m) e.1 = S.pow x.1 m := by
        intro m
        induction m with
        | zero => exact x.2.2
        | succ m ihm =>
          change S.mul (S.mul (S.pow x.1 m) x.1) e.1 = S.mul (S.pow x.1 m) x.1
          rw [S.mul_assoc, S.mul_comm x.1 e.1, ← S.mul_assoc, ihm]
      exact this (k - 1)
  exact ⟨⟨yval, hy_idem, hy_reg⟩, hy_mul⟩

noncomputable def MaxSubgroupAbGroup {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (e : IdemSub S) : AbGroup (MaxSubgroup S hP e) where
  zero := ⟨e.1, S.idem_of_is_idem hP e.2, e.2⟩
  add x y := ⟨S.mul x.1 y.1,
    by rw [S.idem_mul, x.2.1, y.2.1, e.2],
    by rw [S.mul_assoc, y.2.2]⟩
  neg x := Classical.choose (MaxSubgroup.exists_inv S hP e x)
  add_assoc a b c := Subtype.ext (S.mul_assoc _ _ _)
  add_comm a b := Subtype.ext (S.mul_comm _ _)
  zero_add a := Subtype.ext (by change S.mul e.1 a.1 = a.1; rw [S.mul_comm]; exact a.2.2)
  add_left_neg a := Subtype.ext (Classical.choose_spec (MaxSubgroup.exists_inv S hP e a))

theorem MaxSubgroupAbGroup.nsmul_succ_val {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (e : IdemSub S) (m : Nat) (x : MaxSubgroup S hP e) :
    ((MaxSubgroupAbGroup S hP e).nsmul (m + 1) x).1 = S.pow x.1 m := by
  induction m with
  | zero =>
    change S.mul e.1 x.1 = x.1
    rw [S.mul_comm]; exact x.2.2
  | succ m ih =>
    change S.mul ((MaxSubgroupAbGroup S hP e).nsmul (m + 1) x).1 x.1 = S.mul (S.pow x.1 m) x.1
    rw [ih]

noncomputable def MaxSubgroupGroup {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (e : IdemSub S) : PeriodicAbGroup (MaxSubgroup S hP e) where
  toAbGroup := MaxSubgroupAbGroup S hP e
  periodic x := by
    let k := Classical.choose (S.exists_idem_pow hP x.1)
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), Subtype.ext ?_⟩
    rw [MaxSubgroupAbGroup.nsmul_succ_val]
    exact x.2.1

theorem MaxSubgroupGroup.nsmul_succ_val {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (e : IdemSub S) (m : Nat) (x : MaxSubgroup S hP e) :
    ((MaxSubgroupGroup S hP e).nsmul (m + 1) x).1 = S.pow x.1 m :=
  MaxSubgroupAbGroup.nsmul_succ_val S hP e m x

/-- The Clifford group `H0(S) = Tor(∏_{d ∈ E(S)} (G_d × Z/2Z))`. -/
abbrev H0Factor {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (d : IdemSub S) : Type u :=
  MaxSubgroup S hP d × Bool

noncomputable abbrev H0FactorGroup {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (d : IdemSub S) :
    PeriodicAbGroup (H0Factor S hP d) :=
  ProdPeriodicAbGroup (MaxSubgroupGroup S hP d) Z2Group

abbrev H0 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) : Type u :=
  TorProd (H0Factor S hP) (H0FactorGroup S hP)

noncomputable abbrev H0Group {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) :
    PeriodicAbGroup (H0 S hP) :=
  TorProdGroup (H0Factor S hP) (H0FactorGroup S hP)

/-- Subgroup `K_e ≤ H0(S)` of elements vanishing on all `d ≤ e`. -/
def Ke {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (e : α) (y : H0 S hP) : Prop :=
  ∀ d : IdemSub S, S.mul d.1 e = d.1 → y.1 d = (H0FactorGroup S hP d).zero

theorem Ke_zero {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (e : α) :
    Ke S hP e (H0Group S hP).zero :=
  fun _ _ => rfl

theorem Ke_add {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {e : α} {y z : H0 S hP}
    (hy : Ke S hP e y) (hz : Ke S hP e z) :
    Ke S hP e ((H0Group S hP).add y z) := by
  intro d hd
  change (H0FactorGroup S hP d).add (y.1 d) (z.1 d) = (H0FactorGroup S hP d).zero
  rw [hy d hd, hz d hd, (H0FactorGroup S hP d).zero_add]

theorem Ke_neg {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {e : α} {y : H0 S hP}
    (hy : Ke S hP e y) :
    Ke S hP e ((H0Group S hP).neg y) := by
  intro d hd
  change (H0FactorGroup S hP d).neg (y.1 d) = (H0FactorGroup S hP d).zero
  rw [hy d hd, (H0FactorGroup S hP d).neg_zero]

/-- Bounded-order splitting: `K_{e₁} + K_{e₂} = K_{e₁ e₂}`, preserving order bound. -/
theorem Ke_split {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    {e₁ e₂ : α} {z : H0 S hP} (hz : Ke S hP (S.mul e₁ e₂) z)
    {D : Nat} (hD1 : 1 ≤ D) (hDz : (H0Group S hP).nsmul D z = (H0Group S hP).zero) :
    ∃ y₁ y₂ : H0 S hP, Ke S hP e₁ y₁ ∧ Ke S hP e₂ y₂ ∧
      (H0Group S hP).add y₁ y₂ = z ∧
      (H0Group S hP).nsmul D y₁ = (H0Group S hP).zero ∧
      (H0Group S hP).nsmul D y₂ = (H0Group S hP).zero := by
  haveI := Classical.propDecidable
  let f₁ : ∀ d : IdemSub S, H0Factor S hP d :=
    fun d => if S.mul d.1 e₁ = d.1 then (H0FactorGroup S hP d).zero else z.1 d
  let f₂ : ∀ d : IdemSub S, H0Factor S hP d :=
    fun d => if S.mul d.1 e₁ = d.1 then z.1 d else (H0FactorGroup S hP d).zero
  have hDz_d : ∀ d, (H0FactorGroup S hP d).nsmul D (z.1 d) = (H0FactorGroup S hP d).zero := by
    intro d
    have := congrArg (fun u => u.1 d) hDz
    rw [TorProdGroup.nsmul_val] at this
    exact this
  have hf₁_ord : ∀ d, (H0FactorGroup S hP d).nsmul D (f₁ d) = (H0FactorGroup S hP d).zero := by
    intro d; simp only [f₁]; split
    · exact (H0FactorGroup S hP d).nsmul_zero_elem D
    · exact hDz_d d
  have hf₂_ord : ∀ d, (H0FactorGroup S hP d).nsmul D (f₂ d) = (H0FactorGroup S hP d).zero := by
    intro d; simp only [f₂]; split
    · exact hDz_d d
    · exact (H0FactorGroup S hP d).nsmul_zero_elem D
  let y₁ : H0 S hP := ⟨f₁, ⟨D, hD1, hf₁_ord⟩⟩
  let y₂ : H0 S hP := ⟨f₂, ⟨D, hD1, hf₂_ord⟩⟩
  refine ⟨y₁, y₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd; simp only [y₁, f₁, hd, ↓reduceIte]
  · intro d hd
    simp only [y₂, f₂]
    split
    · next hd1 =>
      apply hz d
      rw [← S.mul_assoc, hd1, hd]
    · rfl
  · apply Subtype.ext; funext d
    change (H0FactorGroup S hP d).add (f₁ d) (f₂ d) = z.1 d
    simp only [f₁, f₂]
    split
    · exact (H0FactorGroup S hP d).zero_add _
    · exact (H0FactorGroup S hP d).add_zero _
  · apply Subtype.ext; funext d; rw [TorProdGroup.nsmul_val]; exact hf₁_ord d
  · apply Subtype.ext; funext d; rw [TorProdGroup.nsmul_val]; exact hf₂_ord d

/-- Canonical coset representative `x_r ∈ H0(S)` for any `s ∈ S` (using `π(s)`). -/
noncomputable def xRep {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) : H0 S hP :=
  haveI := Classical.propDecidable
  let r := S.pi hP s
  let e := S.idem hP s
  let k := Classical.choose (S.exists_idem_pow hP r)
  have hk : S.pow r k = e := by
    have : S.idem hP r = S.pow r k := rfl
    rw [← this, S.idem_pi]
  ⟨fun d =>
     if hd : S.mul d.1 e = d.1 then
       (⟨S.mul r d.1,
         by rw [S.idem_mul, S.idem_pi, S.idem_of_is_idem hP d.2, S.mul_comm, hd],
         by rw [S.mul_assoc, d.2]⟩, false)
     else
       (H0FactorGroup S hP d).zero,
   ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun d => by
     dsimp only
     split
     · next hd =>
       rw [ProdPeriodicAbGroup.nsmul_eq]
       apply Prod.ext
       · apply Subtype.ext
         rw [MaxSubgroupGroup.nsmul_succ_val]
         rw [S.pow_mul_distrib, hk, S.pow_idem d.2, S.mul_comm, hd]
         rfl
       · change Z2Group.nsmul (k + 1) false = false
         exact Z2Group.nsmul_zero_elem (k + 1)
     · exact (H0FactorGroup S hP d).nsmul_zero_elem (k + 1)⟩⟩

theorem xRep_nsmul_minOrdG {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    (H0Group S hP).nsmul (S.minOrdG hP s) (xRep S hP s) = (H0Group S hP).zero := by
  apply Subtype.ext; funext d
  rw [TorProdGroup.nsmul_val]
  unfold xRep
  dsimp only
  split
  · next hd =>
    rw [ProdPeriodicAbGroup.nsmul_eq]
    apply Prod.ext
    · apply Subtype.ext
      have hpos : 1 ≤ S.minOrdG hP s := S.minOrdG_pos hP s
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : S.minOrdG hP s ≠ 0)
      rw [hm, MaxSubgroupGroup.nsmul_succ_val, S.pow_mul_distrib]
      have hpow : S.pow (S.pi hP s) m = S.idem hP s := by
        have := S.pow_minOrdG hP s
        rw [hm] at this; exact this
      rw [hpow, S.pow_idem d.2, S.mul_comm, hd]; rfl
    · change Z2Group.nsmul (S.minOrdG hP s) false = false
      exact Z2Group.nsmul_zero_elem _
  · exact (H0FactorGroup S hP d).nsmul_zero_elem _

theorem xRep_pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    xRep S hP (S.pi hP s) = xRep S hP s := by
  apply Subtype.ext; funext d
  unfold xRep
  dsimp only
  by_cases hd : S.mul d.1 (S.idem hP s) = d.1
  · have hd' : S.mul d.1 (S.idem hP (S.pi hP s)) = d.1 := by rw [S.idem_pi]; exact hd
    simp only [hd, hd', ↓reduceDIte]
    exact Prod.ext (Subtype.ext (by change S.mul (S.pi hP (S.pi hP s)) d.1 = S.mul (S.pi hP s) d.1; rw [S.pi_pi])) rfl
  · have hd' : ¬ S.mul d.1 (S.idem hP (S.pi hP s)) = d.1 := by rw [S.idem_pi]; exact hd
    simp only [hd, hd', ↓reduceDIte]

theorem xRep_add_mem_Ke {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (a b : α) :
    Ke S hP (S.idem hP (S.mul a b))
      ((H0Group S hP).add ((H0Group S hP).add (xRep S hP a) (xRep S hP b))
        ((H0Group S hP).neg (xRep S hP (S.mul a b)))) := by
  intro d hd
  rw [S.idem_mul] at hd
  have hda : S.mul d.1 (S.idem hP a) = d.1 := by
    calc S.mul d.1 (S.idem hP a)
      _ = S.mul (S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b))) (S.idem hP a) := by rw [hd]
      _ = S.mul d.1 (S.mul (S.mul (S.idem hP a) (S.idem hP a)) (S.idem hP b)) := by
        rw [S.mul_assoc, S.mul_assoc, S.mul_comm (S.idem hP b) (S.idem hP a), ← S.mul_assoc (S.idem hP a)]
      _ = S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b)) := by rw [S.idem_idem]
      _ = d.1 := hd
  have hdb : S.mul d.1 (S.idem hP b) = d.1 := by
    calc S.mul d.1 (S.idem hP b)
      _ = S.mul (S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b))) (S.idem hP b) := by rw [hd]
      _ = S.mul d.1 (S.mul (S.idem hP a) (S.mul (S.idem hP b) (S.idem hP b))) := by
        rw [S.mul_assoc, S.mul_assoc]
      _ = S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b)) := by rw [S.idem_idem]
      _ = d.1 := hd
  have hdab : S.mul d.1 (S.idem hP (S.mul a b)) = d.1 := by rw [S.idem_mul]; exact hd
  change (H0FactorGroup S hP d).add
    ((H0FactorGroup S hP d).add ((xRep S hP a).1 d) ((xRep S hP b).1 d))
    ((H0FactorGroup S hP d).neg ((xRep S hP (S.mul a b)).1 d))
    = (H0FactorGroup S hP d).zero
  have heq : (H0FactorGroup S hP d).add ((xRep S hP a).1 d) ((xRep S hP b).1 d)
      = (xRep S hP (S.mul a b)).1 d := by
    unfold xRep
    simp only [hda, hdb, hdab, ↓reduceDIte]
    apply Prod.ext
    · apply Subtype.ext
      change S.mul (S.mul (S.pi hP a) d.1) (S.mul (S.pi hP b) d.1) = S.mul (S.pi hP (S.mul a b)) d.1
      rw [S.pi_mul]
      calc S.mul (S.mul (S.pi hP a) d.1) (S.mul (S.pi hP b) d.1)
        _ = S.mul (S.mul (S.pi hP a) (S.pi hP b)) (S.mul d.1 d.1) := by
          rw [S.mul_assoc, ← S.mul_assoc d.1, S.mul_comm d.1 (S.pi hP b),
              S.mul_assoc (S.pi hP b) d.1, ← S.mul_assoc]
        _ = S.mul (S.mul (S.pi hP a) (S.pi hP b)) d.1 := by rw [d.2]
    · rfl
  rw [heq, (H0FactorGroup S hP d).add_right_neg]

/-- The Clifford embedding `pi0 : S → P(H0(S))` defined by `pi0 s g ↔ g - xRep s ∈ K_{e(s)}`. -/
def pi0 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) (g : H0 S hP) : Prop :=
  Ke S hP (S.idem hP s) ((H0Group S hP).add g ((H0Group S hP).neg (xRep S hP s)))

theorem pi0_xRep {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (s : α) :
    pi0 S hP s (xRep S hP s) := by
  unfold pi0
  rw [(H0Group S hP).add_right_neg]
  exact Ke_zero S hP _

theorem pi0_mul {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (a b : α) (g : H0 S hP) :
    pi0 S hP (S.mul a b) g ↔
      ∃ x y : H0 S hP, pi0 S hP a x ∧ pi0 S hP b y ∧ (H0Group S hP).add x y = g := by
  constructor
  · intro hg
    let G := H0Group S hP
    let diff := G.add g (G.neg (G.add (xRep S hP a) (xRep S hP b)))
    have hdiff : Ke S hP (S.mul (S.idem hP a) (S.idem hP b)) diff := by
      rw [← S.idem_mul]
      have h1 := Ke_add S hP hg (Ke_neg S hP (xRep_add_mem_Ke S hP a b))
      have heq : G.add (G.add g (G.neg (xRep S hP (S.mul a b))))
                       (G.neg (G.add (G.add (xRep S hP a) (xRep S hP b))
                                     (G.neg (xRep S hP (S.mul a b))))) = diff := by
        rw [G.neg_add, G.neg_neg]
        calc G.add (G.add g (G.neg (xRep S hP (S.mul a b))))
                   (G.add (G.neg (G.add (xRep S hP a) (xRep S hP b))) (xRep S hP (S.mul a b)))
          _ = G.add (G.add g (G.neg (G.add (xRep S hP a) (xRep S hP b))))
                    (G.add (G.neg (xRep S hP (S.mul a b))) (xRep S hP (S.mul a b))) := by
            rw [G.add_assoc, ← G.add_assoc (G.neg (xRep S hP (S.mul a b))),
                G.add_comm (G.neg (xRep S hP (S.mul a b))) (G.neg (G.add (xRep S hP a) (xRep S hP b))),
                G.add_assoc (G.neg (G.add (xRep S hP a) (xRep S hP b))), ← G.add_assoc]
          _ = diff := by rw [G.add_left_neg, G.add_zero]
      rw [← heq]; exact h1
    obtain ⟨D, hD1, hDdiff⟩ := G.periodic diff
    obtain ⟨k₁, k₂, hk₁, hk₂, hkadd, _, _⟩ :=
      Ke_split S hP hdiff hD1 hDdiff
    refine ⟨G.add (xRep S hP a) k₁, G.add (xRep S hP b) k₂, ?_, ?_, ?_⟩
    · unfold pi0
      have : G.add (G.add (xRep S hP a) k₁) (G.neg (xRep S hP a)) = k₁ := by
        rw [G.add_comm (xRep S hP a) k₁, G.add_assoc, G.add_right_neg, G.add_zero]
      rw [this]; exact hk₁
    · unfold pi0
      have : G.add (G.add (xRep S hP b) k₂) (G.neg (xRep S hP b)) = k₂ := by
        rw [G.add_comm (xRep S hP b) k₂, G.add_assoc, G.add_right_neg, G.add_zero]
      rw [this]; exact hk₂
    · calc G.add (G.add (xRep S hP a) k₁) (G.add (xRep S hP b) k₂)
        _ = G.add (G.add (xRep S hP a) (xRep S hP b)) (G.add k₁ k₂) := by
          rw [G.add_assoc, ← G.add_assoc k₁, G.add_comm k₁ (xRep S hP b),
              G.add_assoc (xRep S hP b) k₁, ← G.add_assoc]
        _ = G.add (G.add (xRep S hP a) (xRep S hP b)) diff := by rw [hkadd]
        _ = g := by
          simp only [diff]
          rw [G.add_comm (G.add (xRep S hP a) (xRep S hP b)), G.add_assoc,
              G.add_left_neg, G.add_zero]
  · rintro ⟨x, y, hx, hy, rfl⟩
    let G := H0Group S hP
    unfold pi0 at hx hy ⊢
    have hkx : Ke S hP (S.idem hP (S.mul a b)) (G.add x (G.neg (xRep S hP a))) := by
      intro d hd
      rw [S.idem_mul] at hd
      apply hx d
      calc S.mul d.1 (S.idem hP a)
        _ = S.mul (S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b))) (S.idem hP a) := by rw [hd]
        _ = S.mul d.1 (S.mul (S.mul (S.idem hP a) (S.idem hP a)) (S.idem hP b)) := by
          rw [S.mul_assoc, S.mul_assoc, S.mul_comm (S.idem hP b) (S.idem hP a), ← S.mul_assoc (S.idem hP a)]
        _ = S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b)) := by rw [S.idem_idem]
        _ = d.1 := hd
    have hky : Ke S hP (S.idem hP (S.mul a b)) (G.add y (G.neg (xRep S hP b))) := by
      intro d hd
      rw [S.idem_mul] at hd
      apply hy d
      calc S.mul d.1 (S.idem hP b)
        _ = S.mul (S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b))) (S.idem hP b) := by rw [hd]
        _ = S.mul d.1 (S.mul (S.idem hP a) (S.mul (S.idem hP b) (S.idem hP b))) := by
          rw [S.mul_assoc, S.mul_assoc]
        _ = S.mul d.1 (S.mul (S.idem hP a) (S.idem hP b)) := by rw [S.idem_idem]
        _ = d.1 := hd
    have hsum := Ke_add S hP (Ke_add S hP hkx hky) (xRep_add_mem_Ke S hP a b)
    have heq : G.add (G.add (G.add x (G.neg (xRep S hP a))) (G.add y (G.neg (xRep S hP b))))
                     (G.add (G.add (xRep S hP a) (xRep S hP b)) (G.neg (xRep S hP (S.mul a b))))
               = G.add (G.add x y) (G.neg (xRep S hP (S.mul a b))) := by
      have h1 : G.add (G.add x (G.neg (xRep S hP a))) (G.add y (G.neg (xRep S hP b)))
          = G.add (G.add x y) (G.neg (G.add (xRep S hP a) (xRep S hP b))) := by
        rw [G.neg_add, G.add_assoc, ← G.add_assoc (G.neg (xRep S hP a)),
            G.add_comm (G.neg (xRep S hP a)) y, G.add_assoc y, ← G.add_assoc]
      rw [h1, G.add_assoc, ← G.add_assoc (G.neg (G.add (xRep S hP a) (xRep S hP b))),
          G.add_left_neg, G.zero_add]
    rw [← heq]; exact hsum

/-- `pi0` separates any two elements with distinct Clifford projections `π(a) ≠ π(b)`. -/
theorem pi0_inj_pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {a b : α}
    (h : ∀ g : H0 S hP, pi0 S hP a g ↔ pi0 S hP b g) :
    S.pi hP a = S.pi hP b := by
  let G := H0Group S hP
  haveI := Classical.propDecidable
  have hle : ∀ u v : α, (∀ g, pi0 S hP u g → pi0 S hP v g) →
      S.mul (S.idem hP v) (S.idem hP u) = S.idem hP v := by
    intro u v huv
    let ev : IdemSub S := ⟨S.idem hP v, S.idem_idem hP v⟩
    apply Classical.byContradiction
    intro hne
    let z : H0 S hP :=
      ⟨fun d => if d = ev then ((MaxSubgroupGroup S hP d).zero, true) else (H0FactorGroup S hP d).zero,
       ⟨2, Nat.le_succ 1, fun d => by
         dsimp only
         split
         · rw [ProdPeriodicAbGroup.nsmul_eq]
           exact Prod.ext ((MaxSubgroupGroup S hP d).nsmul_zero_elem 2) rfl
         · exact (H0FactorGroup S hP d).nsmul_zero_elem 2⟩⟩
    have hzu : Ke S hP (S.idem hP u) z := by
      intro d hd
      change (if d = ev then ((MaxSubgroupGroup S hP d).zero, true) else (H0FactorGroup S hP d).zero)
        = (H0FactorGroup S hP d).zero
      split
      · next hde => subst hde; exact False.elim (hne hd)
      · rfl
    have h1 : pi0 S hP v (xRep S hP u) := huv _ (pi0_xRep S hP u)
    have h2 : pi0 S hP v (G.add (xRep S hP u) z) := by
      apply huv
      unfold pi0
      have : G.add (G.add (xRep S hP u) z) (G.neg (xRep S hP u)) = z := by
        rw [G.add_comm (xRep S hP u) z, G.add_assoc, G.add_right_neg, G.add_zero]
      rw [this]; exact hzu
    have hzv : Ke S hP (S.idem hP v) z := by
      have hsub := Ke_add S hP h2 (Ke_neg S hP h1)
      have heq : G.add (G.add (G.add (xRep S hP u) z) (G.neg (xRep S hP v)))
                       (G.neg (G.add (xRep S hP u) (G.neg (xRep S hP v)))) = z := by
        rw [G.neg_add, G.neg_neg]
        calc G.add (G.add (G.add (xRep S hP u) z) (G.neg (xRep S hP v)))
                   (G.add (G.neg (xRep S hP u)) (xRep S hP v))
          _ = G.add (G.add (G.add (xRep S hP u) z) (G.neg (xRep S hP u)))
                    (G.add (G.neg (xRep S hP v)) (xRep S hP v)) := by
            rw [G.add_assoc, ← G.add_assoc (G.neg (xRep S hP v)),
                G.add_comm (G.neg (xRep S hP v)) (G.neg (xRep S hP u)),
                G.add_assoc (G.neg (xRep S hP u)), ← G.add_assoc]
          _ = z := by
            rw [G.add_left_neg, G.add_zero, G.add_comm (xRep S hP u) z,
                G.add_assoc, G.add_right_neg, G.add_zero]
      rw [← heq]; exact hsub
    have hbot := hzv ev (S.idem_idem hP v)
    simp only [z, ↓reduceIte] at hbot
    have hbool := congrArg Prod.snd hbot
    cases hbool
  have he1 := hle a b (fun g hg => (h g).1 hg)
  have he2 := hle b a (fun g hg => (h g).2 hg)
  have heq_idem : S.idem hP a = S.idem hP b := by
    rw [← he2, S.mul_comm, he1]
  have hab : pi0 S hP b (xRep S hP a) := (h (xRep S hP a)).1 (pi0_xRep S hP a)
  let eb : IdemSub S := ⟨S.idem hP b, S.idem_idem hP b⟩
  have hcoord := hab eb (S.idem_idem hP b)
  change (H0FactorGroup S hP eb).add ((xRep S hP a).1 eb)
    ((H0FactorGroup S hP eb).neg ((xRep S hP b).1 eb)) = (H0FactorGroup S hP eb).zero at hcoord
  have hxeq : (xRep S hP a).1 eb = (xRep S hP b).1 eb := by
    have := congrArg (fun u => (H0FactorGroup S hP eb).add u ((xRep S hP b).1 eb)) hcoord
    rw [(H0FactorGroup S hP eb).add_assoc, (H0FactorGroup S hP eb).add_left_neg,
        (H0FactorGroup S hP eb).add_zero, (H0FactorGroup S hP eb).zero_add] at this
    exact this
  have hfst := congrArg (fun p => p.1.1) hxeq
  unfold xRep at hfst
  have hda : S.mul eb.1 (S.idem hP a) = eb.1 := by rw [heq_idem]; exact S.idem_idem hP b
  have hdb : S.mul eb.1 (S.idem hP b) = eb.1 := S.idem_idem hP b
  simp only [hda, hdb, ↓reduceDIte] at hfst
  change S.mul (S.pi hP a) (S.idem hP b) = S.mul (S.pi hP b) (S.idem hP b) at hfst
  rw [← heq_idem] at hfst
  have ha_reg : S.mul (S.pi hP a) (S.idem hP a) = S.pi hP a := by
    unfold CommSemigroup.pi; rw [S.mul_assoc, S.idem_idem]
  have hb_reg : S.mul (S.pi hP b) (S.idem hP a) = S.pi hP b := by
    rw [heq_idem]; unfold CommSemigroup.pi; rw [S.mul_assoc, S.idem_idem]
  rw [ha_reg, hb_reg] at hfst
  exact hfst

/-! ## Section 3: Prime-Filter Congruence `theta_w`, Quotient `S / theta_w`, and Theorem 1 -/

/-- `inS1 S hP w s` means `e(s) * w = w` (i.e., `χ_w(e(s)) = 1`). -/
def inS1 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w s : α) : Prop :=
  S.mul (S.idem hP s) w = w

theorem inS1_mul {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a b : α) :
    inS1 S hP w (S.mul a b) ↔ inS1 S hP w a ∧ inS1 S hP w b := by
  unfold inS1
  rw [S.idem_mul]
  constructor
  · intro hab
    constructor
    · calc S.mul (S.idem hP a) w
        _ = S.mul (S.idem hP a) (S.mul (S.mul (S.idem hP a) (S.idem hP b)) w) := by rw [hab]
        _ = S.mul (S.mul (S.mul (S.idem hP a) (S.idem hP a)) (S.idem hP b)) w := by
          rw [← S.mul_assoc, ← S.mul_assoc]
        _ = S.mul (S.mul (S.idem hP a) (S.idem hP b)) w := by rw [S.idem_idem]
        _ = w := hab
    · calc S.mul (S.idem hP b) w
        _ = S.mul (S.idem hP b) (S.mul (S.mul (S.idem hP a) (S.idem hP b)) w) := by rw [hab]
        _ = S.mul (S.mul (S.idem hP b) (S.mul (S.idem hP a) (S.idem hP b))) w := (S.mul_assoc _ _ _).symm
        _ = S.mul (S.mul (S.mul (S.idem hP a) (S.idem hP b)) (S.idem hP b)) w := by
          rw [S.mul_comm (S.idem hP b) (S.mul (S.idem hP a) (S.idem hP b))]
        _ = S.mul (S.mul (S.idem hP a) (S.mul (S.idem hP b) (S.idem hP b))) w := by
          rw [S.mul_assoc (S.idem hP a)]
        _ = S.mul (S.mul (S.idem hP a) (S.idem hP b)) w := by rw [S.idem_idem]
        _ = w := hab
  · rintro ⟨ha, hb⟩
    rw [S.mul_assoc, hb, ha]

theorem inS1_pi {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w s : α) :
    inS1 S hP w (S.pi hP s) ↔ inS1 S hP w s := by
  unfold inS1; rw [S.idem_pi]

/-- One symmetric elementary step of `theta_w`. -/
def ThetaStep {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a b : α) : Prop :=
  ∃ s : α, inS1 S hP w s ∧
    ((a = s ∧ b = S.pi hP s) ∨
     (a = S.pi hP s ∧ b = s) ∨
     (∃ y : α, a = S.mul s y ∧ b = S.mul (S.pi hP s) y) ∨
     (∃ y : α, a = S.mul (S.pi hP s) y ∧ b = S.mul s y))

theorem ThetaStep.symm {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (h : ThetaStep S hP w a b) : ThetaStep S hP w b a := by
  obtain ⟨s, hs, hcases⟩ := h
  refine ⟨s, hs, ?_⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inr ⟨y, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨y, rfl, rfl⟩))

theorem ThetaStep.mul_right {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (c : α) (h : ThetaStep S hP w a b) : ThetaStep S hP w (S.mul a c) (S.mul b c) := by
  obtain ⟨s, hs, hcases⟩ := h
  refine ⟨s, hs, ?_⟩
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨c, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c, rfl, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨S.mul y c, S.mul_assoc _ _ _, S.mul_assoc _ _ _⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨S.mul y c, S.mul_assoc _ _ _, S.mul_assoc _ _ _⟩))

/-- The congruence `theta_w` generated by `(s, π(s))` for all `s ∈ S_w^{(1)}`. -/
inductive Theta {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) : α → α → Prop
  | refl (a : α) : Theta S hP w a a
  | step {a b c : α} : ThetaStep S hP w a b → Theta S hP w b c → Theta S hP w a c

theorem Theta.trans {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b c : α}
    (h1 : Theta S hP w a b) (h2 : Theta S hP w b c) : Theta S hP w a c := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Theta.step hs (ih h2)

theorem Theta.symm {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (h : Theta S hP w a b) : Theta S hP w b a := by
  induction h with
  | refl _ => exact Theta.refl _
  | step hs _ ih => exact Theta.trans ih (Theta.step hs.symm (Theta.refl _))

theorem Theta.mul_right {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (c : α) (h : Theta S hP w a b) : Theta S hP w (S.mul a c) (S.mul b c) := by
  induction h with
  | refl _ => exact Theta.refl _
  | step hs _ ih => exact Theta.step (hs.mul_right c) ih

theorem Theta.mul_congr {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a₁ a₂ b₁ b₂ : α}
    (ha : Theta S hP w a₁ a₂) (hb : Theta S hP w b₁ b₂) :
    Theta S hP w (S.mul a₁ b₁) (S.mul a₂ b₂) := by
  apply Theta.trans (ha.mul_right b₁)
  rw [S.mul_comm a₂ b₁, S.mul_comm a₂ b₂]
  exact hb.mul_right a₂

theorem Theta.preserves_inS1 {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (h : Theta S hP w a b) : inS1 S hP w a ↔ inS1 S hP w b := by
  induction h with
  | refl _ => exact Iff.rfl
  | @step x y z hs _ ih =>
    have hstep : inS1 S hP w x ↔ inS1 S hP w y := by
      obtain ⟨s, _, hcases⟩ := hs
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨u, rfl, rfl⟩ | ⟨u, rfl, rfl⟩
      · exact (inS1_pi S hP w _).symm
      · exact inS1_pi S hP w _
      · rw [inS1_mul, inS1_mul, inS1_pi]
      · rw [inS1_mul, inS1_mul, inS1_pi]
    exact hstep.trans ih

/-- The set `C(w) = {w} ∪ {a | ∃ f ∈ E(S), f * w = w ∧ f * a = w}` contains `[w]_{theta_w}`. -/
def Cset {α : Type u} (S : CommSemigroup α) (w a : α) : Prop :=
  a = w ∨ ∃ f : α, S.mul f f = f ∧ S.mul f w = w ∧ S.mul f a = w

theorem Cset_closed_step {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a b : α}
    (ha : Cset S w a) (hstep : ThetaStep S hP w a b) : Cset S w b := by
  obtain ⟨s, hsw, hcases⟩ := hstep
  have he : S.mul (S.idem hP s) (S.idem hP s) = S.idem hP s := S.idem_idem hP s
  have hew : S.mul (S.idem hP s) w = w := hsw
  have hlift : S.mul (S.idem hP s) b = S.mul (S.idem hP s) a → Cset S w b := by
    intro heq
    rcases ha with rfl | ⟨f, hf, hfw, hfa⟩
    · exact Or.inr ⟨S.idem hP s, he, hew, by rw [heq, hew]⟩
    · refine Or.inr ⟨S.mul f (S.idem hP s), ?_, ?_, ?_⟩
      · calc S.mul (S.mul f (S.idem hP s)) (S.mul f (S.idem hP s))
          _ = S.mul (S.mul f f) (S.mul (S.idem hP s) (S.idem hP s)) := by
            rw [S.mul_assoc, ← S.mul_assoc (S.idem hP s), S.mul_comm (S.idem hP s) f,
                S.mul_assoc f (S.idem hP s), ← S.mul_assoc]
          _ = S.mul f (S.idem hP s) := by rw [hf, he]
      · rw [S.mul_assoc, hew, hfw]
      · rw [S.mul_assoc, heq, ← S.mul_assoc, S.mul_comm f (S.idem hP s), S.mul_assoc, hfa, hew]
  apply hlift
  have hpi_abs : S.mul (S.idem hP s) (S.pi hP s) = S.mul (S.idem hP s) s := by
    unfold CommSemigroup.pi
    rw [S.mul_comm s (S.idem hP s), ← S.mul_assoc, he]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨y, rfl, rfl⟩ | ⟨y, rfl, rfl⟩
  · exact hpi_abs
  · exact hpi_abs.symm
  · rw [← S.mul_assoc, hpi_abs, S.mul_assoc]
  · rw [← S.mul_assoc, ← hpi_abs, S.mul_assoc]

theorem Theta.mem_Cset {α : Type u} {S : CommSemigroup α} {hP : S.IsPeriodic} {w a : α}
    (h : Theta S hP w w a) : Cset S w a := by
  suffices ∀ x y, Theta S hP w x y → Cset S w x → Cset S w y from
    this w a h (Or.inl rfl)
  intro x y hxy
  induction hxy with
  | refl _ => intro hx; exact hx
  | step hs _ ih => intro hx; exact ih (Cset_closed_step hx hs)

/-- Theorem 1 (Exact `theta_w` Separation Theorem):
    For any `u ≠ v` with `π(u) = π(v)`, at least one of `w ∈ {u, v}` is non-regular
    and satisfies `¬ Theta S hP w u v`. -/
theorem theta_separates {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {u v : α}
    (hne : u ≠ v) (hpi : S.pi hP u = S.pi hP v) :
    (S.pi hP u ≠ u ∧ ¬ Theta S hP u u v) ∨ (S.pi hP v ≠ v ∧ ¬ Theta S hP v v u) := by
  have heq_idem : S.idem hP u = S.idem hP v := by
    rw [← S.idem_pi hP u, hpi, S.idem_pi hP v]
  by_cases hu : S.pi hP u = u
  · have hv : S.pi hP v ≠ v := by
      intro hv; apply hne; rw [← hu, hpi, hv]
    refine Or.inr ⟨hv, fun hth => ?_⟩
    rcases hth.mem_Cset with heq | ⟨f, _, _, hfu⟩
    · exact hne heq
    · apply hv
      unfold CommSemigroup.pi
      rw [← heq_idem, ← hfu, S.mul_assoc, S.mul_comm u (S.idem hP u)]
      have : S.mul (S.idem hP u) u = u := by rw [S.mul_comm]; exact hu
      rw [this]
  · by_cases hth_u : Theta S hP u u v
    · rcases hth_u.mem_Cset with heq | ⟨f, _, _, hfv⟩
      · exact False.elim (hne heq.symm)
      · have hv : S.pi hP v ≠ v := by
          intro hv
          apply hu
          unfold CommSemigroup.pi
          rw [heq_idem, ← hfv, S.mul_assoc, S.mul_comm v (S.idem hP v)]
          have : S.mul (S.idem hP v) v = v := by rw [S.mul_comm]; exact hv
          rw [this]
        refine Or.inr ⟨hv, fun hth_v => ?_⟩
        rcases hth_v.mem_Cset with heq | ⟨g, _, hgv, hgu⟩
        · exact hne heq
        · apply hne
          calc u = S.mul f v := hfv.symm
            _ = S.mul f (S.mul g v) := by rw [hgv]
            _ = S.mul g (S.mul f v) := by rw [← S.mul_assoc, S.mul_comm f g, S.mul_assoc]
            _ = S.mul g u := by rw [hfv]
            _ = v := hgu
    · exact Or.inl ⟨hu, hth_u⟩

/-- Setoid and quotient semigroup `T = S / theta_w`. -/
def ThetaSetoid {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) : Setoid α where
  r := Theta S hP w
  iseqv := ⟨Theta.refl, Theta.symm, Theta.trans⟩

abbrev QuotS {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) : Type u :=
  Quotient (ThetaSetoid S hP w)

abbrev qmk {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) (a : α) : QuotS S hP w :=
  Quotient.mk (ThetaSetoid S hP w) a

def QuotSemigroup {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) :
    CommSemigroup (QuotS S hP w) where
  mul := Quotient.lift₂ (fun a b => qmk S hP w (S.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (Theta.mul_congr ha hb))
  mul_assoc a b c := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    induction c using Quotient.ind with | _ z =>
    exact congrArg (qmk S hP w) (S.mul_assoc x y z)
  mul_comm a b := by
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    exact congrArg (qmk S hP w) (S.mul_comm x y)

theorem QuotSemigroup.mul_qmk {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a b : α) :
    (QuotSemigroup S hP w).mul (qmk S hP w a) (qmk S hP w b) = qmk S hP w (S.mul a b) := rfl

theorem QuotSemigroup.pow_mk {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) (n : Nat) :
    (QuotSemigroup S hP w).pow (qmk S hP w a) n = qmk S hP w (S.pow a n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (QuotSemigroup S hP w).mul ((QuotSemigroup S hP w).pow (qmk S hP w a) n) (qmk S hP w a) = _
    rw [ih]; rfl

theorem QuotSemigroup.isPeriodic {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) :
    (QuotSemigroup S hP w).IsPeriodic := by
  intro q
  induction q using Quotient.ind with | _ a =>
  obtain ⟨m, d, hmd⟩ := hP a
  refine ⟨m, d, ?_⟩
  rw [QuotSemigroup.pow_mk, QuotSemigroup.pow_mk, hmd]

theorem QuotSemigroup.idem_mk {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) :
    (QuotSemigroup S hP w).idem (QuotSemigroup.isPeriodic S hP w) (qmk S hP w a) =
      qmk S hP w (S.idem hP a) := by
  let k := Classical.choose (S.exists_idem_pow hP a)
  have hk : S.mul (S.pow a k) (S.pow a k) = S.pow a k := S.idem_idem hP a
  have hqk : (QuotSemigroup S hP w).mul ((QuotSemigroup S hP w).pow (qmk S hP w a) k)
      ((QuotSemigroup S hP w).pow (qmk S hP w a) k) =
      (QuotSemigroup S hP w).pow (qmk S hP w a) k := by
    rw [QuotSemigroup.pow_mk, QuotSemigroup.mul_qmk]
    exact congrArg (qmk S hP w) hk
  rw [(QuotSemigroup S hP w).idem_eq_of_pow_idem (QuotSemigroup.isPeriodic S hP w) hqk,
      QuotSemigroup.pow_mk]
  rfl

theorem QuotSemigroup.pi_mk {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) :
    (QuotSemigroup S hP w).pi (QuotSemigroup.isPeriodic S hP w) (qmk S hP w a) =
      qmk S hP w (S.pi hP a) := by
  unfold CommSemigroup.pi
  rw [QuotSemigroup.idem_mk]
  rfl

theorem QuotSemigroup.minIdx_mk_le {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) :
    (QuotSemigroup S hP w).minIdx (QuotSemigroup.isPeriodic S hP w) (qmk S hP w a) ≤ S.minIdx hP a := by
  unfold CommSemigroup.minIdx
  apply Nat.succ_le_succ
  apply natFind_min
  rw [QuotSemigroup.pow_mk, QuotSemigroup.idem_mk, QuotSemigroup.mul_qmk]
  exact congrArg (qmk S hP w) (S.pow_minIdx_reg hP a)

theorem QuotSemigroup.minOrdG_mk_le {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) :
    (QuotSemigroup S hP w).minOrdG (QuotSemigroup.isPeriodic S hP w) (qmk S hP w a) ≤ S.minOrdG hP a := by
  unfold CommSemigroup.minOrdG
  apply Nat.succ_le_succ
  apply natFind_min
  rw [QuotSemigroup.pi_mk, QuotSemigroup.pow_mk, QuotSemigroup.idem_mk]
  exact congrArg (qmk S hP w) (S.pow_minOrdG hP a)

/-- Well-defined `T1` predicate on `T = S / theta_w`: `inT1 t ↔ e(t) * w0 = w0`. -/
def inT1 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α) (t : QuotS S hP w) : Prop :=
  (QuotSemigroup S hP w).mul
    ((QuotSemigroup S hP w).idem (QuotSemigroup.isPeriodic S hP w) t)
    (qmk S hP w w) = qmk S hP w w

theorem inT1_mk_iff {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w a : α) :
    inT1 S hP w (qmk S hP w a) ↔ inS1 S hP w a := by
  unfold inT1
  rw [QuotSemigroup.idem_mk, QuotSemigroup.mul_qmk]
  constructor
  · intro hq
    have hth : Theta S hP w w (S.mul (S.idem hP a) w) := Quotient.exact hq.symm
    rcases hth.mem_Cset with heq | ⟨f, _, hfw, hfa⟩
    · exact heq
    · unfold inS1
      calc S.mul (S.idem hP a) w
        _ = S.mul (S.idem hP a) (S.mul f w) := by rw [hfw]
        _ = S.mul f (S.mul (S.idem hP a) w) := by rw [← S.mul_assoc, S.mul_comm (S.idem hP a) f, S.mul_assoc]
        _ = w := hfa
  · intro hs1
    exact congrArg (qmk S hP w) hs1

theorem inT1_regular {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) (w : α)
    {t : QuotS S hP w} (ht : inT1 S hP w t) :
    (QuotSemigroup S hP w).pi (QuotSemigroup.isPeriodic S hP w) t = t := by
  induction t using Quotient.ind with | _ a =>
  rw [QuotSemigroup.pi_mk]
  have hs1 : inS1 S hP w a := (inT1_mk_iff S hP w a).1 ht
  exact Quotient.sound (Theta.step ⟨a, hs1, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩ (Theta.refl _))

theorem w0_not_inT1 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {w : α}
    (hw : S.pi hP w ≠ w) : ¬ inT1 S hP w (qmk S hP w w) := by
  rw [inT1_mk_iff]
  unfold inS1
  intro heq
  apply hw
  unfold CommSemigroup.pi
  rw [S.mul_comm]; exact heq

theorem no_reg_T0_divides_w0 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {w : α}
    {r t : QuotS S hP w} (hr_reg : (QuotSemigroup S hP w).pi (QuotSemigroup.isPeriodic S hP w) r = r)
    (hr_T0 : ¬ inT1 S hP w r) :
    (QuotSemigroup S hP w).mul r t ≠ qmk S hP w w := by
  intro hmul
  apply hr_T0
  unfold inT1
  let T := QuotSemigroup S hP w
  let hPT := QuotSemigroup.isPeriodic S hP w
  have hr_reg' : T.mul r (T.idem hPT r) = r := hr_reg
  calc T.mul (T.idem hPT r) (qmk S hP w w)
    _ = T.mul (T.idem hPT r) (T.mul r t) := by rw [hmul]
    _ = T.mul (T.mul r (T.idem hPT r)) t := by rw [← T.mul_assoc, T.mul_comm (T.idem hPT r) r]
    _ = T.mul r t := by rw [hr_reg']
    _ = qmk S hP w w := hmul

/-! ## Section 4: N-Stage Fresh-Coordinate Construction for `T = S / theta_w` -/

/-- `HasProdSum T A xs t g` means `xs` is a nonempty list of `(τ × G)` pairs
    whose `T`-product is `t` and whose `A`-sum is `g`. -/
inductive HasProdSum {τ : Type u} {G : Type v} (T : CommSemigroup τ) (A : AbGroup G) :
    List (τ × G) → τ → G → Prop
  | single (t : τ) (g : G) : HasProdSum T A [(t, g)] t g
  | cons (t : τ) (g : G) {xs : List (τ × G)} {t' : τ} {g' : G} :
      HasProdSum T A xs t' g' → HasProdSum T A ((t, g) :: xs) (T.mul t t') (A.add g g')

theorem HasProdSum.append {τ : Type u} {G : Type v} {T : CommSemigroup τ} {A : AbGroup G}
    {xs ys : List (τ × G)} {tx ty : τ} {gx gy : G}
    (hx : HasProdSum T A xs tx gx) (hy : HasProdSum T A ys ty gy) :
    HasProdSum T A (xs ++ ys) (T.mul tx ty) (A.add gx gy) := by
  induction hx with
  | single t g => exact HasProdSum.cons t g hy
  | cons t g _ ih =>
    rw [List.cons_append, T.mul_assoc, A.add_assoc]
    exact HasProdSum.cons t g ih

/-- Classical count of elements in a list satisfying a predicate `P`. -/
noncomputable def countP {α : Type u} (P : α → Prop) : List α → Nat
  | [] => 0
  | x :: xs =>
    haveI := Classical.propDecidable
    (if P x then 1 else 0) + countP P xs

theorem countP_append {α : Type u} (P : α → Prop) (xs ys : List α) :
    countP P (xs ++ ys) = countP P xs + countP P ys := by
  induction xs with
  | nil => simp [countP]
  | cons x xs ih =>
    simp only [List.cons_append, countP, ih, Nat.add_assoc]

theorem countP_pos_of_mem {α : Type u} {P : α → Prop} {x : α} {xs : List α}
    (hx : x ∈ xs) (hP : P x) : 1 ≤ countP P xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    unfold countP
    cases hx with
    | head => simp [hP]
    | tail _ hmem =>
      have := ih hmem
      omega

theorem exists_mem_of_countP_pos {α : Type u} {P : α → Prop} {xs : List α}
    (h : 1 ≤ countP P xs) : ∃ x, x ∈ xs ∧ P x := by
  induction xs with
  | nil => simp [countP] at h
  | cons y ys ih =>
    unfold countP at h
    by_cases hy : P y
    · exact ⟨y, List.Mem.head _, hy⟩
    · simp only [hy, ↓reduceIte, Nat.zero_add] at h
      obtain ⟨x, hx, hPx⟩ := ih h
      exact ⟨x, List.Mem.tail _ hx, hPx⟩

/-- Removing one occurrence of `p` from a list with `HasProdSum` (when not the only element). -/
theorem HasProdSum.extract {τ : Type u} {G : Type v} {T : CommSemigroup τ} {A : AbGroup G}
    {xs : List (τ × G)} {tx : τ} {gx : G} (hxs : HasProdSum T A xs tx gx)
    {p : τ × G} (hp : p ∈ xs) :
    (xs = [p] ∧ tx = p.1 ∧ gx = p.2) ∨
    ∃ ys : List (τ × G), ∃ ty : τ, ∃ gy : G,
      HasProdSum T A ys ty gy ∧
      tx = T.mul p.1 ty ∧ gx = A.add p.2 gy ∧
      ys.length + 1 = xs.length ∧
      (∀ q, q ∈ ys → q ∈ xs) ∧
      (∀ P : τ × G → Prop,
        countP P xs = countP P ys + (by haveI := Classical.propDecidable; exact if P p then 1 else 0)) := by
  induction hxs with
  | single t g =>
    cases hp with
    | head => exact Or.inl ⟨rfl, rfl, rfl⟩
    | tail _ h => cases h
  | @cons t g rest t' g' hrest ih =>
    cases hp with
    | head =>
      refine Or.inr ⟨rest, t', g', hrest, rfl, rfl, rfl, fun q hq => List.Mem.tail _ hq, fun P => ?_⟩
      simp only [countP]; omega
    | tail _ hmem =>
      rcases ih hmem with ⟨rfl, rfl, rfl⟩ | ⟨ys, ty, gy, hys, hty, hgy, hlen, hsub, hcnt⟩
      · refine Or.inr ⟨[(t, g)], t, g, HasProdSum.single t g, T.mul_comm t p.1, A.add_comm g p.2,
          rfl, fun q hq => ?_, fun P => ?_⟩
        · cases hq with
          | head => exact List.Mem.head _
          | tail _ h => cases h
        · simp only [countP]; omega
      · refine Or.inr ⟨(t, g) :: ys, T.mul t ty, A.add g gy, HasProdSum.cons t g hys, ?_, ?_, ?_, ?_, fun P => ?_⟩
        · rw [hty, ← T.mul_assoc, T.mul_comm t p.1, T.mul_assoc]
        · rw [hgy, ← A.add_assoc, A.add_comm g p.2, A.add_assoc]
        · simp only [List.length]; omega
        · intro q hq
          cases hq with
          | head => exact List.Mem.head _
          | tail _ hq' => exact List.Mem.tail _ (hsub q hq')
        · have hf := hcnt P
          simp only [countP]; omega

/-- Bounded-order splitting of `pi0 (a * b) h` into `h₁ ∈ pi0 a` and `h₂ ∈ pi0 b`. -/
theorem splitPi0_bounded {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (a b : α) (h : H0 S hP) (hh : pi0 S hP (S.mul a b) h)
    {D : Nat} (hD1 : 1 ≤ D) (hDh : (H0Group S hP).nsmul D h = (H0Group S hP).zero) :
    ∃ h₁ h₂ : H0 S hP, pi0 S hP a h₁ ∧ pi0 S hP b h₂ ∧
      (H0Group S hP).add h₁ h₂ = h ∧
      (H0Group S hP).nsmul (D * S.minOrdG hP a * S.minOrdG hP b) h₁ = (H0Group S hP).zero ∧
      (H0Group S hP).nsmul (D * S.minOrdG hP a * S.minOrdG hP b) h₂ = (H0Group S hP).zero := by
  let G := H0Group S hP
  let M := D * S.minOrdG hP a * S.minOrdG hP b
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hD1 (S.minOrdG_pos hP a)) (S.minOrdG_pos hP b)
  let diff := G.add h (G.neg (G.add (xRep S hP a) (xRep S hP b)))
  have hdiff_Ke : Ke S hP (S.mul (S.idem hP a) (S.idem hP b)) diff := by
    rw [← S.idem_mul]
    have h1 := Ke_add S hP hh (Ke_neg S hP (xRep_add_mem_Ke S hP a b))
    have heq : G.add (G.add h (G.neg (xRep S hP (S.mul a b))))
                     (G.neg (G.add (G.add (xRep S hP a) (xRep S hP b))
                                   (G.neg (xRep S hP (S.mul a b))))) = diff := by
      rw [G.neg_add, G.neg_neg]
      calc G.add (G.add h (G.neg (xRep S hP (S.mul a b))))
                 (G.add (G.neg (G.add (xRep S hP a) (xRep S hP b))) (xRep S hP (S.mul a b)))
        _ = G.add (G.add h (G.neg (G.add (xRep S hP a) (xRep S hP b))))
                  (G.add (G.neg (xRep S hP (S.mul a b))) (xRep S hP (S.mul a b))) := by
          rw [G.add_assoc, ← G.add_assoc (G.neg (xRep S hP (S.mul a b))),
              G.add_comm (G.neg (xRep S hP (S.mul a b))) (G.neg (G.add (xRep S hP a) (xRep S hP b))),
              G.add_assoc (G.neg (G.add (xRep S hP a) (xRep S hP b))), ← G.add_assoc]
        _ = diff := by rw [G.add_left_neg, G.add_zero]
    rw [← heq]; exact h1
  have hM_h : G.nsmul M h = G.zero :=
    G.nsmul_dvd ⟨S.minOrdG hP a * S.minOrdG hP b, by simp only [M, Nat.mul_assoc]⟩ hDh
  have hM_xa : G.nsmul M (xRep S hP a) = G.zero :=
    G.nsmul_dvd ⟨D * S.minOrdG hP b, by
      simp only [M]; rw [Nat.mul_right_comm D (S.minOrdG hP a) (S.minOrdG hP b), Nat.mul_comm]⟩
      (xRep_nsmul_minOrdG S hP a)
  have hM_xb : G.nsmul M (xRep S hP b) = G.zero :=
    G.nsmul_dvd ⟨D * S.minOrdG hP a, by simp only [M, Nat.mul_comm]⟩ (xRep_nsmul_minOrdG S hP b)
  have hM_diff : G.nsmul M diff = G.zero := by
    simp only [diff]
    rw [G.nsmul_add, G.nsmul_neg, G.nsmul_add, hM_h, hM_xa, hM_xb, G.zero_add, G.zero_add, G.neg_zero]
  obtain ⟨k₁, k₂, hk₁, hk₂, hkadd, hMk₁, hMk₂⟩ := Ke_split S hP hdiff_Ke hM1 hM_diff
  refine ⟨G.add (xRep S hP a) k₁, G.add (xRep S hP b) k₂, ?_, ?_, ?_, ?_, ?_⟩
  · unfold pi0
    have : G.add (G.add (xRep S hP a) k₁) (G.neg (xRep S hP a)) = k₁ := by
      rw [G.add_comm (xRep S hP a) k₁, G.add_assoc, G.add_right_neg, G.add_zero]
    rw [this]; exact hk₁
  · unfold pi0
    have : G.add (G.add (xRep S hP b) k₂) (G.neg (xRep S hP b)) = k₂ := by
      rw [G.add_comm (xRep S hP b) k₂, G.add_assoc, G.add_right_neg, G.add_zero]
    rw [this]; exact hk₂
  · calc G.add (G.add (xRep S hP a) k₁) (G.add (xRep S hP b) k₂)
      _ = G.add (G.add (xRep S hP a) (xRep S hP b)) (G.add k₁ k₂) := by
        rw [G.add_assoc, ← G.add_assoc k₁, G.add_comm k₁ (xRep S hP b),
            G.add_assoc (xRep S hP b) k₁, ← G.add_assoc]
      _ = G.add (G.add (xRep S hP a) (xRep S hP b)) diff := by rw [hkadd]
      _ = h := by
        simp only [diff]
        rw [G.add_comm (G.add (xRep S hP a) (xRep S hP b)), G.add_assoc, G.add_left_neg, G.add_zero]
  · rw [G.nsmul_add, hM_xa, hMk₁, G.zero_add]
  · rw [G.nsmul_add, hM_xb, hMk₂, G.zero_add]

/-- Canonical choice of bounded-order `pi0` splitting. -/
noncomputable def splitPi0 {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (a b : α) (h : H0 S hP) (hh : pi0 S hP (S.mul a b) h) : H0 S hP × H0 S hP :=
  let hper := (H0Group S hP).periodic h
  let D := natFind (P := fun n => 1 ≤ n ∧ (H0Group S hP).nsmul n h = (H0Group S hP).zero) hper
  have hD : 1 ≤ D ∧ (H0Group S hP).nsmul D h = (H0Group S hP).zero := natFind_spec hper
  let hex := splitPi0_bounded S hP a b h hh hD.1 hD.2
  (Classical.choose hex, Classical.choose (Classical.choose_spec hex))

theorem splitPi0_spec {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (a b : α) (h : H0 S hP) (hh : pi0 S hP (S.mul a b) h) :
    pi0 S hP a (splitPi0 S hP a b h hh).1 ∧
    pi0 S hP b (splitPi0 S hP a b h hh).2 ∧
    (H0Group S hP).add (splitPi0 S hP a b h hh).1 (splitPi0 S hP a b h hh).2 = h := by
  unfold splitPi0
  dsimp only
  have hspec := Classical.choose_spec (Classical.choose_spec (splitPi0_bounded S hP a b h hh
    (natFind_spec ((H0Group S hP).periodic h)).1
    (natFind_spec ((H0Group S hP).periodic h)).2))
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩

theorem splitPi0_order {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic)
    (a b : α) (h : H0 S hP) (hh : pi0 S hP (S.mul a b) h)
    {D : Nat} (hD1 : 1 ≤ D) (hDh : (H0Group S hP).nsmul D h = (H0Group S hP).zero) :
    (H0Group S hP).nsmul (fact D * S.minOrdG hP a * S.minOrdG hP b) (splitPi0 S hP a b h hh).1 = (H0Group S hP).zero ∧
    (H0Group S hP).nsmul (fact D * S.minOrdG hP a * S.minOrdG hP b) (splitPi0 S hP a b h hh).2 = (H0Group S hP).zero := by
  unfold splitPi0
  dsimp only
  have hD₀ : 1 ≤ natFind ((H0Group S hP).periodic h) ∧
      (H0Group S hP).nsmul (natFind ((H0Group S hP).periodic h)) h = (H0Group S hP).zero :=
    natFind_spec ((H0Group S hP).periodic h)
  have hD₀_le : natFind ((H0Group S hP).periodic h) ≤ D :=
    natFind_min ((H0Group S hP).periodic h) D ⟨hD1, hDh⟩
  have hdvd : natFind ((H0Group S hP).periodic h) ∣ fact D := dvd_fact hD₀.1 hD₀_le
  have hspec := Classical.choose_spec (Classical.choose_spec (splitPi0_bounded S hP a b h hh hD₀.1 hD₀.2))
  have hdvd_full : natFind ((H0Group S hP).periodic h) * S.minOrdG hP a * S.minOrdG hP b ∣
      fact D * S.minOrdG hP a * S.minOrdG hP b := by
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q, ?_⟩
    rw [hq]
    calc natFind ((H0Group S hP).periodic h) * q * S.minOrdG hP a * S.minOrdG hP b
      _ = natFind ((H0Group S hP).periodic h) * S.minOrdG hP a * q * S.minOrdG hP b := by
        rw [Nat.mul_right_comm _ q]
      _ = natFind ((H0Group S hP).periodic h) * S.minOrdG hP a * S.minOrdG hP b * q := by
        rw [Nat.mul_right_comm _ q]
  exact ⟨(H0Group S hP).nsmul_dvd hdvd_full hspec.2.2.2.1,
         (H0Group S hP).nsmul_dvd hdvd_full hspec.2.2.2.2⟩

/-- Structural recursion on `n : Nat`: cumulative coordinates `CumData T hPT n` up to level `n`,
    and new coordinates `NewData T hPT n` at exact level `n`. -/
noncomputable def CumData {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    Nat → Σ C : Type u, (C → Nat)
  | 0 => ⟨τ, fun t => T.minIdx hPT t + 2⟩
  | n + 1 =>
    let prev := CumData T hPT n
    let NewC := τ × τ × (H0 T hPT × DirectSumCyclic prev.1 prev.2)
    let newO : NewC → Nat := fun ⟨a, b, _⟩ => max (T.minIdx hPT a) (T.minIdx hPT b) + 2
    ⟨Sum prev.1 NewC, Sum.elim prev.2 newO⟩

abbrev CumCoord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat) : Type u :=
  (CumData T hPT n).1

noncomputable abbrev cumOrd {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat) :
    CumCoord T hPT n → Nat :=
  (CumData T hPT n).2

abbrev CumZ {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat) : Type u :=
  DirectSumCyclic (CumCoord T hPT n) (cumOrd T hPT n)

abbrev NewCoord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) : Nat → Type u
  | 0 => τ
  | n + 1 => τ × τ × (H0 T hPT × CumZ T hPT n)

noncomputable def newOrd {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    (n : Nat) → NewCoord T hPT n → Nat
  | 0, t => T.minIdx hPT t + 2
  | _ + 1, ⟨a, b, _⟩ => max (T.minIdx hPT a) (T.minIdx hPT b) + 2

theorem newOrd_ge2 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat)
    (c : NewCoord T hPT n) : 2 ≤ newOrd T hPT n c := by
  cases n with
  | zero => exact Nat.le_add_left 2 _
  | succ n => exact Nat.le_add_left 2 _

abbrev Coord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) : Type u :=
  Σ n : Nat, NewCoord T hPT n

noncomputable abbrev coordOrd {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    Coord T hPT → Nat :=
  fun ⟨n, c⟩ => newOrd T hPT n c

theorem coordOrd_ge2 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic)
    (c : Coord T hPT) : 2 ≤ coordOrd T hPT c :=
  newOrd_ge2 T hPT c.1 c.2

abbrev ZSpace {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) : Type u :=
  DirectSumCyclic (Coord T hPT) (coordOrd T hPT)

noncomputable abbrev ZGroup {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    PeriodicAbGroup (ZSpace T hPT) :=
  DirectSumCyclicGroup (coordOrd T hPT) (coordOrd_ge2 T hPT)

abbrev GSpace {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) : Type u :=
  H0 T hPT × ZSpace T hPT

noncomputable abbrev GGroup {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    PeriodicAbGroup (GSpace T hPT) :=
  ProdPeriodicAbGroup (H0Group T hPT) (ZGroup T hPT)

noncomputable abbrev zBasis {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic)
    (c : Coord T hPT) : ZSpace T hPT :=
  DirectSumCyclic.basis (coordOrd T hPT) (coordOrd_ge2 T hPT) c

/-- Map `CumCoord n` into `Coord` with level `≤ n`. -/
def cumToCoord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    (n : Nat) → CumCoord T hPT n → Coord T hPT
  | 0, t => ⟨0, t⟩
  | n + 1, Sum.inl x => cumToCoord T hPT n x
  | n + 1, Sum.inr y => ⟨n + 1, y⟩

theorem cumToCoord_level_le {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    ∀ (n : Nat) (x : CumCoord T hPT n), (cumToCoord T hPT n x).1 ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, Sum.inl x => Nat.le_succ_of_le (cumToCoord_level_le T hPT n x)
  | n + 1, Sum.inr _ => Nat.le_refl (n + 1)

theorem cumToCoord_ord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    ∀ (n : Nat) (x : CumCoord T hPT n), coordOrd T hPT (cumToCoord T hPT n x) = cumOrd T hPT n x
  | 0, _ => rfl
  | n + 1, Sum.inl x => cumToCoord_ord T hPT n x
  | _ + 1, Sum.inr _ => rfl

/-- Inverse partial map from `Coord` (with `c.1 ≤ n`) into `CumCoord n`. -/
def coordToCum {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    (n : Nat) → (c : Coord T hPT) → c.1 ≤ n → CumCoord T hPT n
  | 0, ⟨0, t⟩, _ => t
  | 0, ⟨k + 1, _⟩, h => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, ⟨k, y⟩, h =>
    if hk : k ≤ n then Sum.inl (coordToCum T hPT n ⟨k, y⟩ hk)
    else
      have heq : k = n + 1 := Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))
      Sum.inr (Eq.rec (motive := fun m _ => NewCoord T hPT m) y heq)

theorem coordToCum_cumToCoord {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    ∀ (n : Nat) (x : CumCoord T hPT n),
      coordToCum T hPT n (cumToCoord T hPT n x) (cumToCoord_level_le T hPT n x) = x
  | 0, _ => rfl
  | n + 1, Sum.inl x => by
    simp only [cumToCoord, coordToCum]
    have hle := cumToCoord_level_le T hPT n x
    simp only [hle, ↓reduceDIte]
    exact congrArg Sum.inl (coordToCum_cumToCoord T hPT n x)
  | n + 1, Sum.inr y => by
    simp only [cumToCoord, coordToCum]
    have hnot : ¬ (n + 1 ≤ n) := Nat.not_succ_le_self n
    simp only [hnot, ↓reduceDIte]; rfl

theorem cumToCoord_coordToCum {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) :
    ∀ (n : Nat) (c : Coord T hPT) (h : c.1 ≤ n),
      cumToCoord T hPT n (coordToCum T hPT n c h) = c
  | 0, ⟨0, _⟩, _ => rfl
  | 0, ⟨k + 1, _⟩, h => False.elim (Nat.not_succ_le_zero k h)
  | n + 1, ⟨k, y⟩, h => by
    simp only [coordToCum]
    by_cases hk : k ≤ n
    · simp only [hk, ↓reduceDIte, cumToCoord]
      exact cumToCoord_coordToCum T hPT n ⟨k, y⟩ hk
    · simp only [hk, ↓reduceDIte, cumToCoord]
      have heq : k = n + 1 := Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hk))
      subst heq; rfl

/-- Embed `CumZ n` into `ZSpace` (supported on levels `≤ n`). -/
def liftZ {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat)
    (f : CumZ T hPT n) : ZSpace T hPT :=
  ⟨fun c => if h : c.1 ≤ n then f.1 (coordToCum T hPT n c h) else 0,
   fun c => by
     dsimp only; split
     · next h =>
       have hlt := f.2.1 (coordToCum T hPT n c h)
       rw [← cumToCoord_ord T hPT n, cumToCoord_coordToCum T hPT n c h] at hlt
       exact hlt
     · exact Nat.lt_of_lt_of_le Nat.zero_lt_two (coordOrd_ge2 T hPT c),
   by
     obtain ⟨L, hL⟩ := f.2.2
     refine ⟨L.map (cumToCoord T hPT n), fun c hne => ?_⟩
     dsimp only at hne
     split at hne
     · next h =>
       have hmem := hL (coordToCum T hPT n c h) hne
       have hmap := List.mem_map_of_mem (f := cumToCoord T hPT n) hmem
       rw [cumToCoord_coordToCum T hPT n c h] at hmap
       exact hmap
     · exact False.elim (hne rfl)⟩

theorem liftZ_level_gt {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (n : Nat)
    (f : CumZ T hPT n) (c : Coord T hPT) (hc : n < c.1) :
    (liftZ T hPT n f).1 c = 0 := by
  dsimp only [liftZ]
  have hnot : ¬ (c.1 ≤ n) := by omega
  simp [hnot]

/-- Every element of `ZSpace` lies in `liftZ n` for some `n : Nat`. -/
theorem exists_liftZ {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic)
    (z : ZSpace T hPT) : ∃ n : Nat, ∃ f : CumZ T hPT n, liftZ T hPT n f = z := by
  obtain ⟨L, hL⟩ := z.2.2
  let N := L.foldl (fun acc c => max acc c.1) 0
  have hN : ∀ xs : List (Coord T hPT), ∀ acc : Nat, ∀ c, c ∈ xs → c.1 ≤ xs.foldl (fun a x => max a x.1) acc := by
    intro xs
    induction xs with
    | nil => intro _ _ hc; cases hc
    | cons x xs ih =>
      intro acc c hc
      have hmono : ∀ ys : List (Coord T hPT), ∀ a : Nat, a ≤ ys.foldl (fun u y => max u y.1) a := by
        intro ys
        induction ys with
        | nil => intro a; exact Nat.le_refl a
        | cons y ys ihy =>
          intro a
          exact Nat.le_trans (Nat.le_max_left a y.1) (ihy (max a y.1))
      cases hc with
      | head =>
        exact Nat.le_trans (Nat.le_max_right acc x.1) (hmono xs _)
      | tail _ hmem =>
        exact ih (max acc x.1) c hmem
  let f : CumZ T hPT N :=
    ⟨fun x => z.1 (cumToCoord T hPT N x),
     fun x => by rw [← cumToCoord_ord T hPT N x]; exact z.2.1 _,
     ⟨L.filterMap (fun c => if h : c.1 ≤ N then some (coordToCum T hPT N c h) else none), by
       intro x hne
       have hmem : cumToCoord T hPT N x ∈ L := hL _ hne
       rw [List.mem_filterMap]
       refine ⟨cumToCoord T hPT N x, hmem, ?_⟩
       have hle := cumToCoord_level_le T hPT N x
       simp only [hle, ↓reduceDIte, coordToCum_cumToCoord]⟩⟩
  refine ⟨N, f, ?_⟩
  apply Subtype.ext; funext c
  dsimp only [liftZ, f]
  split
  · next h => rw [cumToCoord_coordToCum T hPT N c h]
  · next hnot =>
    by_cases hz0 : z.1 c = 0
    · exact hz0.symm
    · exfalso; exact hnot (hN L 0 c (hL c hz0))

/-- Lift `CumZ m` into `CumZ n` when `m ≤ n`. -/
def liftCum {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {m n : Nat} (hmn : m ≤ n)
    (f : CumZ T hPT m) : CumZ T hPT n :=
  ⟨fun x =>
     if hx : (cumToCoord T hPT n x).1 ≤ m then
       f.1 (coordToCum T hPT m (cumToCoord T hPT n x) hx)
     else 0,
   fun x => by
     dsimp only; split
     · next hx =>
       have hlt := f.2.1 (coordToCum T hPT m (cumToCoord T hPT n x) hx)
       rw [← cumToCoord_ord T hPT m, cumToCoord_coordToCum T hPT m _ hx, cumToCoord_ord T hPT n] at hlt
       exact hlt
     · rw [← cumToCoord_ord T hPT n]
       exact Nat.lt_of_lt_of_le Nat.zero_lt_two (coordOrd_ge2 T hPT _),
   by
     obtain ⟨L, hL⟩ := f.2.2
     refine ⟨L.map (fun y => coordToCum T hPT n (cumToCoord T hPT m y)
       (Nat.le_trans (cumToCoord_level_le T hPT m y) hmn)), fun x hne => ?_⟩
     dsimp only at hne
     split at hne
     · next hx =>
       let y := coordToCum T hPT m (cumToCoord T hPT n x) hx
       have hmem : y ∈ L := hL y hne
       have hmap := List.mem_map_of_mem
         (f := fun y => coordToCum T hPT n (cumToCoord T hPT m y)
           (Nat.le_trans (cumToCoord_level_le T hPT m y) hmn)) hmem
       have heq : coordToCum T hPT n (cumToCoord T hPT m y)
           (Nat.le_trans (cumToCoord_level_le T hPT m y) hmn) = x := by
         simp only [y, cumToCoord_coordToCum T hPT m _ hx, coordToCum_cumToCoord]
       rw [heq] at hmap
       exact hmap
     · exact False.elim (hne rfl)⟩

theorem liftZ_liftCum {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {m n : Nat}
    (hmn : m ≤ n) (f : CumZ T hPT m) :
    liftZ T hPT n (liftCum T hPT hmn f) = liftZ T hPT m f := by
  apply Subtype.ext; funext c
  dsimp only [liftZ, liftCum]
  by_cases hm : c.1 ≤ m
  · have hn : c.1 ≤ n := Nat.le_trans hm hmn
    simp only [hm, hn, ↓reduceDIte, cumToCoord_coordToCum]
  · by_cases hn : c.1 ≤ n
    · simp only [hm, hn, ↓reduceDIte, cumToCoord_coordToCum]
    · simp only [hm, hn, ↓reduceDIte]

/-! ### Stage Sets `A_raw` and `A` for a single quotient `T` with target `w0` -/

/-- Abstract `T1` predicate on `T` relative to `w0`: `e(t) * w0 = w0`. -/
def inT1Abs {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 t : τ) : Prop :=
  T.mul (T.idem hPT t) w0 = w0

/-- Stage-`n` image for regular elements `r ∈ R(T)`: supported on levels `≤ n`. -/
def A_reg {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) (n : Nat) (r : τ)
    (g : GSpace T hPT) : Prop :=
  pi0 T hPT r g.1 ∧ (inT1Abs T hPT w0 r → g.2 = (ZGroup T hPT).zero) ∧ (∀ c : Coord T hPT, n < c.1 → g.2.1 c = 0)

/-- Additive closure of a family `P : τ → GSpace T hPT → Prop`. -/
def AddClose {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic)
    (P : τ → GSpace T hPT → Prop) (t : τ) (g : GSpace T hPT) : Prop :=
  ∃ xs : List (τ × GSpace T hPT),
    HasProdSum T (GGroup T hPT).toAbGroup xs t g ∧ ∀ p, p ∈ xs → P p.1 p.2

/-- Stage-`n` raw generators `A_raw n t g` (recursive on `n : Nat`). -/
def A_raw {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) :
    Nat → τ → GSpace T hPT → Prop
  | 0, t, g =>
    (T.pi hPT t = t ∧ A_reg T hPT w0 0 t g) ∨
    (T.pi hPT t ≠ t ∧ g = (xRep T hPT t, zBasis T hPT ⟨0, t⟩))
  | n + 1, t, g =>
    (T.pi hPT t = t ∧ A_reg T hPT w0 (n + 1) t g) ∨
    (T.pi hPT t ≠ t ∧ (
      AddClose T hPT (A_raw T hPT w0 n) t g ∨
      -- Substep (i): T1-left division
      (∃ r : τ, inT1Abs T hPT w0 r ∧ ∃ g_rt : GSpace T hPT,
        AddClose T hPT (A_raw T hPT w0 n) (T.mul r t) g_rt ∧
        pi0 T hPT t g.1 ∧ g.2 = g_rt.2 ∧
        pi0 T hPT r ((H0Group T hPT).add g_rt.1 ((H0Group T hPT).neg g.1))) ∨
      -- Substep (ii): R ∩ T0 multiplication
      (∃ r : τ, T.pi hPT r = r ∧ ¬ inT1Abs T hPT w0 r ∧
        ∃ (g_rt : H0 T hPT × CumZ T hPT n) (hh : pi0 T hPT (T.mul r t) g_rt.1),
          g = ((splitPi0 T hPT r t g_rt.1 hh).2, zBasis T hPT ⟨n + 1, (r, t, g_rt)⟩)) ∨
      -- Substep (iii): N × N splitting
      (∃ a b : τ, T.pi hPT a ≠ a ∧ T.pi hPT b ≠ b ∧
        ∃ (g_ab : H0 T hPT × CumZ T hPT n) (hh : pi0 T hPT (T.mul a b) g_ab.1),
          AddClose T hPT (A_raw T hPT w0 n) (T.mul a b) (g_ab.1, liftZ T hPT n g_ab.2) ∧
          ((t = a ∧ g = ((splitPi0 T hPT a b g_ab.1 hh).1, zBasis T hPT ⟨n + 1, (a, b, g_ab)⟩)) ∨
           (t = b ∧ g = ((splitPi0 T hPT a b g_ab.1 hh).2,
             (ZGroup T hPT).add (liftZ T hPT n g_ab.2)
               ((ZGroup T hPT).neg (zBasis T hPT ⟨n + 1, (a, b, g_ab)⟩))))))))

/-- Stage-`n` closed sets `A_stage n t g`. -/
abbrev A_stage {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (n : Nat) (t : τ) (g : GSpace T hPT) : Prop :=
  AddClose T hPT (A_raw T hPT w0 n) t g

theorem AddClose.of_mem {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic}
    {P : τ → GSpace T hPT → Prop} {t : τ} {g : GSpace T hPT} (h : P t g) :
    AddClose T hPT P t g :=
  ⟨[(t, g)], HasProdSum.single t g, fun p hp => by cases hp with | head => exact h | tail _ h' => cases h'⟩

theorem AddClose.add {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic}
    {P : τ → GSpace T hPT → Prop} {a b : τ} {ga gb : GSpace T hPT}
    (ha : AddClose T hPT P a ga) (hb : AddClose T hPT P b gb) :
    AddClose T hPT P (T.mul a b) ((GGroup T hPT).add ga gb) := by
  obtain ⟨xs, hxs, hPx⟩ := ha
  obtain ⟨ys, hys, hPy⟩ := hb
  refine ⟨xs ++ ys, hxs.append hys, fun p hp => ?_⟩
  rcases List.mem_append.1 hp with hx | hy
  · exact hPx p hx
  · exact hPy p hy

theorem AddClose.flatten {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic}
    {P : τ → GSpace T hPT → Prop} {xs : List (τ × GSpace T hPT)} {t : τ} {g : GSpace T hPT}
    (hxs : HasProdSum T (GGroup T hPT).toAbGroup xs t g)
    (hP : ∀ p, p ∈ xs → AddClose T hPT P p.1 p.2) :
    AddClose T hPT P t g := by
  induction hxs with
  | single t g => exact hP (t, g) (List.Mem.head _)
  | cons t g _ ih =>
    exact AddClose.add (hP (t, g) (List.Mem.head _)) (ih (fun p hp => hP p (List.Mem.tail _ hp)))

theorem A_raw_pi0 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) :
    ∀ n t g, A_raw T hPT w0 n t g → pi0 T hPT t g.1
  | 0, t, g, h => by
    rcases h with ⟨_, hreg⟩ | ⟨_, rfl⟩
    · exact hreg.1
    · exact pi0_xRep T hPT t
  | n + 1, t, g, h => by
    rcases h with ⟨_, hreg⟩ | ⟨_, hcases⟩
    · exact hreg.1
    · rcases hcases with hAn | ⟨_, _, _, _, hpi, _, _⟩ | ⟨r, _, _, g_rt, hh, rfl⟩ |
        ⟨a, b, _, _, g_ab, hh, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · obtain ⟨xs, hxs, hPx⟩ := hAn
        have hstage_pi : ∀ ys u gu, HasProdSum T (GGroup T hPT).toAbGroup ys u gu →
            (∀ q, q ∈ ys → A_raw T hPT w0 n q.1 q.2) → pi0 T hPT u gu.1 := by
          intro ys u gu hys
          induction hys with
          | single t' g' => intro hq; exact A_raw_pi0 T hPT w0 n t' g' (hq _ (List.Mem.head _))
          | cons t' g' _ ih =>
            intro hq
            rw [pi0_mul]
            exact ⟨g'.1, _, A_raw_pi0 T hPT w0 n t' g' (hq _ (List.Mem.head _)),
              ih (fun q hm => hq q (List.Mem.tail _ hm)), rfl⟩
        exact hstage_pi xs t g hxs hPx
      · exact hpi
      · exact (splitPi0_spec T hPT r t g_rt.1 hh).2.1
      · exact (splitPi0_spec T hPT t _ g_ab.1 hh).1
      · exact (splitPi0_spec T hPT _ t g_ab.1 hh).2.1

theorem A_stage_pi0 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    {n : Nat} {t : τ} {g : GSpace T hPT} (h : A_stage T hPT w0 n t g) :
    pi0 T hPT t g.1 := by
  obtain ⟨xs, hxs, hPx⟩ := h
  induction hxs with
  | single t' g' => exact A_raw_pi0 T hPT w0 n t' g' (hPx _ (List.Mem.head _))
  | cons t' g' _ ih =>
    rw [pi0_mul]
    exact ⟨g'.1, _, A_raw_pi0 T hPT w0 n t' g' (hPx _ (List.Mem.head _)),
      ih (fun p hp => hPx p (List.Mem.tail _ hp)), rfl⟩

theorem A_raw_mono_succ {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (n : Nat) {t : τ} {g : GSpace T hPT} (hr : A_raw T hPT w0 n t g) :
    A_raw T hPT w0 (n + 1) t g := by
  cases n with
  | zero =>
    rcases hr with ⟨hreg, hA⟩ | ⟨hne, hg⟩
    · exact Or.inl ⟨hreg, hA.1, hA.2.1, fun c hc => hA.2.2 c (Nat.lt_of_le_of_lt (Nat.zero_le 1) hc)⟩
    · exact Or.inr ⟨hne, Or.inl (AddClose.of_mem (Or.inr ⟨hne, hg⟩))⟩
  | succ m =>
    rcases hr with ⟨hreg, hA⟩ | ⟨hne, hcases⟩
    · exact Or.inl ⟨hreg, hA.1, hA.2.1, fun c hc => hA.2.2 c (Nat.lt_of_le_of_lt (Nat.le_succ _) hc)⟩
    · exact Or.inr ⟨hne, Or.inl (AddClose.of_mem (Or.inr ⟨hne, hcases⟩))⟩

theorem A_stage_mono_succ {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (n : Nat) {t : τ} {g : GSpace T hPT} (h : A_stage T hPT w0 n t g) :
    A_stage T hPT w0 (n + 1) t g := by
  obtain ⟨xs, hxs, hPx⟩ := h
  exact ⟨xs, hxs, fun p hp => A_raw_mono_succ T hPT w0 n (hPx p hp)⟩

theorem A_stage_mono {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    {m n : Nat} (hmn : m ≤ n) {t : τ} {g : GSpace T hPT} (h : A_stage T hPT w0 m t g) :
    A_stage T hPT w0 n t g := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact A_stage_mono_succ T hPT w0 _ ih

/-- Every `A_raw n t g` (for ALL `t : τ`) has `g.2` supported on levels `≤ n`. -/
theorem A_raw_level_le {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) :
    ∀ n t g, A_raw T hPT w0 n t g → ∀ c : Coord T hPT, n < c.1 → g.2.1 c = 0
  | 0, t, g, h, c, hc => by
    rcases h with ⟨_, hreg⟩ | ⟨_, rfl⟩
    · exact hreg.2.2 c hc
    · dsimp only [zBasis, DirectSumCyclic.basis]
      have hne : c ≠ ⟨0, t⟩ := by intro heq; rw [heq] at hc; exact Nat.not_lt_zero 0 hc
      simp [hne]
  | n + 1, t, g, h, c, hc => by
    have hstage : ∀ t' g', A_stage T hPT w0 n t' g' → ∀ c' : Coord T hPT, n < c'.1 → g'.2.1 c' = 0 := by
      intro t' g' hs c' hc'
      obtain ⟨xs, hxs, hPx⟩ := hs
      induction hxs with
      | single u gu => exact A_raw_level_le T hPT w0 n u gu (hPx _ (List.Mem.head _)) c' hc'
      | cons u gu _ ih =>
        change (gu.2.1 c' + _) % coordOrd T hPT c' = 0
        rw [A_raw_level_le T hPT w0 n u gu (hPx _ (List.Mem.head _)) c' hc',
            ih (fun p hp => hPx p (List.Mem.tail _ hp))]
        exact Nat.zero_mod _
    rcases h with ⟨_, hreg⟩ | ⟨_, hcases⟩
    · exact hreg.2.2 c hc
    · rcases hcases with hAn | ⟨_, _, g_rt, hArt, _, hg2, _⟩ | ⟨r, _, _, g_rt, _, rfl⟩ |
        ⟨a, b, _, _, g_ab, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hstage t g hAn c (Nat.lt_of_le_of_lt (Nat.le_succ n) hc)
      · rw [hg2]; exact hstage _ g_rt hArt c (Nat.lt_of_le_of_lt (Nat.le_succ n) hc)
      · dsimp only [zBasis, DirectSumCyclic.basis]
        have hne : c ≠ ⟨n + 1, (r, t, g_rt)⟩ := by intro heq; rw [heq] at hc; exact Nat.lt_irrefl _ hc
        simp [hne]
      · dsimp only [zBasis, DirectSumCyclic.basis]
        have hne : c ≠ ⟨n + 1, (t, b, g_ab)⟩ := by intro heq; rw [heq] at hc; exact Nat.lt_irrefl _ hc
        simp [hne]
      · change ((liftZ T hPT n g_ab.2).1 c +
          (coordOrd T hPT c - (zBasis T hPT ⟨n + 1, (a, t, g_ab)⟩).1 c) % coordOrd T hPT c) % coordOrd T hPT c = 0
        rw [liftZ_level_gt T hPT n g_ab.2 c (Nat.lt_of_le_of_lt (Nat.le_succ n) hc)]
        have hne : c ≠ ⟨n + 1, (a, t, g_ab)⟩ := by intro heq; rw [heq] at hc; exact Nat.lt_irrefl _ hc
        dsimp only [zBasis, DirectSumCyclic.basis]
        simp [hne, Nat.mod_self]

theorem A_stage_level_le {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    {n : Nat} {t : τ} {g : GSpace T hPT} (h : A_stage T hPT w0 n t g)
    (c : Coord T hPT) (hc : n < c.1) : g.2.1 c = 0 := by
  obtain ⟨xs, hxs, hPx⟩ := h
  induction hxs with
  | single u gu => exact A_raw_level_le T hPT w0 n u gu (hPx _ (List.Mem.head _)) c hc
  | cons u gu _ ih =>
    change (gu.2.1 c + _) % coordOrd T hPT c = 0
    rw [A_raw_level_le T hPT w0 n u gu (hPx _ (List.Mem.head _)) c hc,
        ih (fun p hp => hPx p (List.Mem.tail _ hp))]
    exact Nat.zero_mod _

/-! ### Section 4C: Counting, Coordinate Arithmetic, and the Main Invariants `INV_A` / `INV_B` -/

/-- Sum of `c`-coordinates of a list of `(τ × GSpace)` pairs. -/
def listZSum {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (c : Coord T hPT) :
    List (τ × GSpace T hPT) → Nat
  | [] => 0
  | p :: xs => p.2.2.1 c + listZSum T hPT c xs

theorem HasProdSum.zcoord {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic}
    {xs : List (τ × GSpace T hPT)} {t : τ} {g : GSpace T hPT}
    (hxs : HasProdSum T (GGroup T hPT).toAbGroup xs t g) (c : Coord T hPT) :
    g.2.1 c = listZSum T hPT c xs % coordOrd T hPT c := by
  induction hxs with
  | single u gu =>
    simp only [listZSum, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (gu.2.2.1 c)).symm
  | cons u gu _ ih =>
    change (gu.2.1 c + _) % coordOrd T hPT c = (gu.2.1 c + _) % coordOrd T hPT c
    rw [ih, Nat.add_mod_mod]

theorem HasProdSum.mem_divides {τ : Type u} {G : Type v} {T : CommSemigroup τ} {A : AbGroup G}
    {xs : List (τ × G)} {t : τ} {g : G} (hxs : HasProdSum T A xs t g)
    {p : τ × G} (hp : p ∈ xs) :
    t = p.1 ∨ ∃ y : τ, t = T.mul p.1 y := by
  rcases hxs.extract hp with ⟨_, ht, _⟩ | ⟨_, ty, _, _, ht, _, _, _, _⟩
  · exact Or.inl ht
  · exact Or.inr ⟨ty, ht⟩

theorem HasProdSum.pow_divides {τ : Type u} {G : Type v} {T : CommSemigroup τ} {A : AbGroup G}
    (a : τ) : ∀ (k : Nat) (xs : List (τ × G)) (t : τ) (g : G),
    HasProdSum T A xs t g → k + 1 ≤ countP (fun p => p.1 = a) xs →
    t = T.pow a k ∨ ∃ y : τ, t = T.mul (T.pow a k) y := by
  intro k
  induction k with
  | zero =>
    intro xs t g hxs hcnt
    obtain ⟨p, hp, hpa⟩ := exists_mem_of_countP_pos hcnt
    rw [← hpa]
    exact hxs.mem_divides hp
  | succ k ih =>
    intro xs t g hxs hcnt
    have hpos : 1 ≤ countP (fun p => p.1 = a) xs := Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) hcnt
    obtain ⟨p, hp, hpa⟩ := exists_mem_of_countP_pos hpos
    rcases hxs.extract hp with ⟨rfl, _, _⟩ | ⟨ys, ty, gy, hys, hty, _, _, _, hfilt⟩
    · simp [countP, hpa] at hcnt
    · have hys_cnt : k + 1 ≤ countP (fun q => q.1 = a) ys := by
        have hf := hfilt (fun q => q.1 = a)
        simp only [hpa, ↓reduceIte] at hf
        omega
      rcases ih ys ty gy hys hys_cnt with hEq | ⟨y, hy⟩
      · left; rw [hty, hpa, hEq, T.mul_comm]; rfl
      · right; refine ⟨y, ?_⟩
        rw [hty, hpa, hy, ← T.mul_assoc, T.mul_comm a (T.pow a k)]; rfl

/-- No regular element of `T0` equals or divides `v`. -/
def NoRegT0Div {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 v : τ) : Prop :=
  ∀ r : τ, T.pi hPT r = r → ¬ inT1Abs T hPT w0 r → r ≠ v ∧ ∀ y : τ, T.mul r y ≠ v

theorem NoRegT0Div_w0 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {w0 : τ}
    (hw0 : T.pi hPT w0 ≠ w0) : NoRegT0Div T hPT w0 w0 := by
  intro r hr_reg hr_T0
  constructor
  · intro heq; subst heq; exact hw0 hr_reg
  · intro y hmul
    apply hr_T0
    unfold inT1Abs
    have hr' : T.mul r (T.idem hPT r) = r := hr_reg
    calc T.mul (T.idem hPT r) w0
      _ = T.mul (T.idem hPT r) (T.mul r y) := by rw [hmul]
      _ = T.mul (T.mul r (T.idem hPT r)) y := by rw [← T.mul_assoc, T.mul_comm (T.idem hPT r) r]
      _ = T.mul r y := by rw [hr']
      _ = w0 := hmul

theorem count_lt_minIdx {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic} {w0 v : τ}
    (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t)
    (hno : NoRegT0Div T hPT w0 v)
    {xs : List (τ × GSpace T hPT)} {g : GSpace T hPT}
    (hxs : HasProdSum T (GGroup T hPT).toAbGroup xs v g)
    {a : τ} (ha : T.pi hPT a ≠ a) :
    countP (fun p => p.1 = a) xs < T.minIdx hPT a := by
  apply Classical.byContradiction
  intro hnot
  have hge : T.minIdx hPT a ≤ countP (fun p => p.1 = a) xs := Nat.le_of_not_lt hnot
  have hpos := T.minIdx_pos hPT a
  have hge' : (T.minIdx hPT a - 1) + 1 ≤ countP (fun p => p.1 = a) xs := by omega
  let r := T.pow a (T.minIdx hPT a - 1)
  have hr_idem : T.idem hPT r = T.idem hPT a := by
    have hpow : ∀ m, T.idem hPT (T.pow a m) = T.idem hPT a := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm =>
        change T.idem hPT (T.mul (T.pow a m) a) = T.idem hPT a
        rw [T.idem_mul, ihm, T.idem_idem]
    exact hpow _
  have hr_reg : T.pi hPT r = r := by
    unfold CommSemigroup.pi
    rw [hr_idem]
    exact T.pow_minIdx_reg hPT a
  have hr_T0 : ¬ inT1Abs T hPT w0 r := by
    intro ht1
    apply ha
    apply hT1_reg a
    unfold inT1Abs at ht1 ⊢
    rw [← hr_idem]; exact ht1
  rcases HasProdSum.pow_divides a (T.minIdx hPT a - 1) xs v g hxs hge' with heq | ⟨y, hy⟩
  · exact (hno r hr_reg hr_T0).1 heq.symm
  · exact (hno r hr_reg hr_T0).2 y hy.symm

/-- Modular arithmetic helper: if `ca < ord`, `cb < ord`, and `(ca + cb * (ord - 1)) % ord = 0`, then `ca = cb`. -/
theorem mod_sub_zero_eq {ca cb ord : Nat} (hca : ca < ord) (hcb : cb < ord)
    (hmod : (ca + cb * (ord - 1)) % ord = 0) : ca = cb := by
  have h1 : ca + cb * (ord - 1) + cb = ca + cb * ord := by
    cases ord with
    | zero => omega
    | succ m => simp [Nat.mul_succ]; omega
  have h2 : (ca + cb * (ord - 1) + cb) % ord = ca := by
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hca]
  have h3 : (ca + cb * (ord - 1) + cb) % ord = cb := by
    rw [Nat.add_mod, hmod, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hcb]
  rw [← h2, h3]

/-- Separating target class `BadV` for `INV_B`: closed under multiplying by idempotents in `F(w0)`. -/
def BadV {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 v : τ) : Prop :=
  T.pi hPT v ≠ v ∧ ¬ Cset T w0 v ∧
  NoRegT0Div T hPT w0 v ∧
  (∀ f : τ, T.mul f f = f → T.mul f w0 = w0 → NoRegT0Div T hPT w0 (T.mul f v)) ∧
  T.pi hPT v = T.pi hPT w0

theorem BadV_mul_idem {τ : Type u} {T : CommSemigroup τ} {hPT : T.IsPeriodic} {w0 v f : τ}
    (hv : BadV T hPT w0 v) (hf : T.mul f f = f) (hfw : T.mul f w0 = w0) :
    BadV T hPT w0 (T.mul f v) := by
  obtain ⟨_, hnotC, _, hnoF, hpi⟩ := hv
  have hno_fv : NoRegT0Div T hPT w0 (T.mul f v) := hnoF f hf hfw
  refine ⟨?_, ?_, hno_fv, ?_, ?_⟩
  · -- T.pi (f * v) ≠ f * v
    intro hreg
    have hT0 : ¬ inT1Abs T hPT w0 (T.mul f v) := by
      intro ht1
      unfold inT1Abs at ht1
      rw [T.idem_mul, T.idem_of_is_idem hPT hf, T.mul_assoc] at ht1
      -- f * (e(v) * w0) = w0, wait: we need e(v) * w0 = w0 → e(w0) * w0 = w0!
      have hev : T.idem hPT v = T.idem hPT w0 := by
        rw [← T.idem_pi hPT v, hpi, T.idem_pi hPT w0]
      rw [hev] at ht1
      have hw0_reg : T.pi hPT w0 = w0 := by
        unfold CommSemigroup.pi
        rw [T.mul_comm w0 (T.idem hPT w0)]
        calc T.mul (T.idem hPT w0) w0
          _ = T.mul (T.idem hPT w0) (T.mul f w0) := by rw [hfw]
          _ = T.mul f (T.mul (T.idem hPT w0) w0) := by rw [← T.mul_assoc, T.mul_comm (T.idem hPT w0) f, T.mul_assoc]
          _ = w0 := ht1
      -- Contradicts ¬ Cset T w0 v? No, contradicts hv.1! Wait: π(v) = π(w0) = w0, and e(v) = e(w0)
      -- Actually, if T.pi w0 = w0, then f * v ∈ T1? No, we have hno_fv! Wait: if w0 is non-regular, hw0_reg is false!
      -- Even simpler: we don't even need hw0! From ht1, f * e(v) * w0 = w0 → e(v) * w0 = w0 → f * v is in T1 → contradicts hpi?
      -- Wait: if T.pi w0 = w0, then w0 = T.pi w0 = T.pi v = v * e(v), and e(v) * w0 = w0 → e(v) ∈ F(w0) and e(v) * v = w0 → Cset T w0 v!!
      apply hnotC
      refine Or.inr ⟨T.idem hPT w0, T.idem_idem hPT w0, ?_, ?_⟩
      · calc T.mul (T.idem hPT w0) w0
          _ = T.mul (T.idem hPT w0) (T.mul f w0) := by rw [hfw]
          _ = T.mul f (T.mul (T.idem hPT w0) w0) := by rw [← T.mul_assoc, T.mul_comm (T.idem hPT w0) f, T.mul_assoc]
          _ = w0 := ht1
      · rw [← hev, T.mul_comm, show T.mul v (T.idem hPT v) = T.pi hPT v from rfl, hpi, hw0_reg]
    exact (hno_fv (T.mul f v) hreg hT0).1 rfl
  · -- ¬ Cset T w0 (f * v)
    intro hC
    apply hnotC
    rcases hC with heq | ⟨g, hg, hgw, hgv⟩
    · exact Or.inr ⟨f, hf, hfw, heq⟩
    · refine Or.inr ⟨T.mul g f, ?_, ?_, ?_⟩
      · calc T.mul (T.mul g f) (T.mul g f)
          _ = T.mul (T.mul g g) (T.mul f f) := by
            rw [T.mul_assoc, ← T.mul_assoc f, T.mul_comm f g, T.mul_assoc g f, ← T.mul_assoc]
          _ = T.mul g f := by rw [hg, hf]
      · rw [T.mul_assoc, hfw, hgw]
      · rw [T.mul_assoc]; exact hgv
  · -- ∀ g, NoRegT0Div (g * (f * v))
    intro g hg hgw
    rw [← T.mul_assoc]
    apply hnoF (T.mul g f)
    · calc T.mul (T.mul g f) (T.mul g f)
        _ = T.mul (T.mul g g) (T.mul f f) := by
          rw [T.mul_assoc, ← T.mul_assoc f, T.mul_comm f g, T.mul_assoc g f, ← T.mul_assoc]
        _ = T.mul g f := by rw [hg, hf]
    · rw [T.mul_assoc, hfw, hgw]
  · -- T.pi (f * v) = T.pi w0
    rw [T.pi_mul, hpi, ← T.pi_mul, hfw]

/-- Helper: given `r ∈ T1`, there exists `r_inv ∈ T1` with `r * r_inv = e(r)` and `pi0 r_inv (-(h_r))`. -/
theorem exists_T1_inv {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {w0 r : τ}
    (hr : inT1Abs T hPT w0 r) (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t) :
    ∃ r_inv : τ, inT1Abs T hPT w0 r_inv ∧ T.mul r r_inv = T.idem hPT r ∧
      ∀ h : H0 T hPT, pi0 T hPT r h → pi0 T hPT r_inv ((H0Group T hPT).neg h) := by
  let e : IdemSub T := ⟨T.idem hPT r, T.idem_idem hPT r⟩
  let rsub : MaxSubgroup T hPT e := ⟨r, rfl, hT1_reg r hr⟩
  obtain ⟨y, hy⟩ := MaxSubgroup.exists_inv T hPT e rsub
  refine ⟨y.1, ?_, ?_, ?_⟩
  · unfold inT1Abs; rw [y.2.1]; exact hr
  · rw [T.mul_comm]; exact hy
  · intro h hh
    let G := H0Group T hPT
    -- h ∈ pi0 r means h - xRep r ∈ K_{e}. We want (-h) - xRep y ∈ K_{e}.
    -- Note xRep r + xRep y - xRep (r * y) ∈ K_{e}, and xRep (r * y) = xRep e ∈ K_e? Wait:
    -- (xRep e)_d = (e * d, false) = (d, false) = 0_d for d ≤ e, so xRep e = 0!
    have hxe : xRep T hPT (T.idem hPT r) = G.zero := by
      apply Subtype.ext; funext d
      unfold xRep; dsimp only
      split
      · next hd =>
        apply Prod.ext
        · apply Subtype.ext
          change T.mul (T.pi hPT (T.idem hPT r)) d.1 = d.1
          have hpi_e : T.pi hPT (T.idem hPT r) = T.idem hPT r := by
            unfold CommSemigroup.pi
            rw [T.idem_of_is_idem hPT (T.idem_idem hPT r), T.idem_idem hPT r]
          rw [hpi_e, T.mul_comm]
          rw [T.idem_of_is_idem hPT (T.idem_idem hPT r)] at hd
          exact hd
        · rfl
      · rfl
    have hxy_Ke : Ke T hPT (T.idem hPT r) (G.add (xRep T hPT r) (xRep T hPT y.1)) := by
      have h1 := xRep_add_mem_Ke T hPT r y.1
      have hmul : T.mul r y.1 = T.idem hPT r := by rw [T.mul_comm]; exact hy
      rw [hmul, T.idem_of_is_idem hPT (T.idem_idem hPT r), hxe, G.neg_zero, G.add_zero] at h1
      exact h1
    unfold pi0
    rw [y.2.1]
    have hsum := Ke_neg T hPT (Ke_add T hPT hh hxy_Ke)
    have heq : G.neg (G.add (G.add h (G.neg (xRep T hPT r))) (G.add (xRep T hPT r) (xRep T hPT y.1)))
        = G.add (G.neg h) (G.neg (xRep T hPT y.1)) := by
      have h2 : G.add (G.add h (G.neg (xRep T hPT r))) (G.add (xRep T hPT r) (xRep T hPT y.1))
          = G.add h (xRep T hPT y.1) := by
        rw [G.add_assoc, ← G.add_assoc (G.neg (xRep T hPT r)), G.add_left_neg, G.zero_add]
      rw [h2, G.neg_add]
    rw [← heq]; exact hsum

theorem inT1Abs_mul {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 a b : τ) :
    inT1Abs T hPT w0 (T.mul a b) ↔ inT1Abs T hPT w0 a ∧ inT1Abs T hPT w0 b :=
  inS1_mul T hPT w0 a b

/-- Every element in `A_stage n t g` with `inT1Abs t` has `g.2 = 0`. -/
theorem A_stage_inT1_z_zero {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t)
    {n : Nat} {t : τ} {g : GSpace T hPT} (ht : inT1Abs T hPT w0 t)
    (hg : A_stage T hPT w0 n t g) : g.2 = (ZGroup T hPT).zero := by
  obtain ⟨xs, hxs, hPx⟩ := hg
  induction hxs with
  | single u gu =>
    have hu := hPx (u, gu) (List.Mem.head _)
    have hreg := hT1_reg u ht
    cases n with
    | zero =>
      rcases hu with ⟨_, hA⟩ | ⟨hne, _⟩
      · exact hA.2.1 ht
      · exact False.elim (hne hreg)
    | succ m =>
      rcases hu with ⟨_, hA⟩ | ⟨hne, _⟩
      · exact hA.2.1 ht
      · exact False.elim (hne hreg)
  | cons u gu _ ih =>
    have ⟨hu1, hr1⟩ := (inT1Abs_mul T hPT w0 u _).1 ht
    have hgu : gu.2 = (ZGroup T hPT).zero := by
      have hu := hPx (u, gu) (List.Mem.head _)
      have hreg := hT1_reg u hu1
      cases n with
      | zero =>
        rcases hu with ⟨_, hA⟩ | ⟨hne, _⟩
        · exact hA.2.1 hu1
        · exact False.elim (hne hreg)
      | succ m =>
        rcases hu with ⟨_, hA⟩ | ⟨hne, _⟩
        · exact hA.2.1 hu1
        · exact False.elim (hne hreg)
    have hrest := ih hr1 (fun p hp => hPx p (List.Mem.tail _ hp))
    change (ZGroup T hPT).add gu.2 _ = (ZGroup T hPT).zero
    rw [hgu, hrest, (ZGroup T hPT).zero_add]

/-- Helper predicates for Substep (ii) and Substep (iii) at stage `n + 1`. -/
def isSub2 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) (n : Nat)
    (p : τ × GSpace T hPT) : Prop :=
  T.pi hPT p.1 ≠ p.1 ∧
  ∃ r : τ, T.pi hPT r = r ∧ ¬ inT1Abs T hPT w0 r ∧
    ∃ (g_rt : H0 T hPT × CumZ T hPT n) (hh : pi0 T hPT (T.mul r p.1) g_rt.1),
      p.2 = ((splitPi0 T hPT r p.1 g_rt.1 hh).2, zBasis T hPT ⟨n + 1, (r, p.1, g_rt)⟩)

def isSub3 {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ) (n : Nat)
    (p : τ × GSpace T hPT) : Prop :=
  T.pi hPT p.1 ≠ p.1 ∧
  ∃ a b : τ, T.pi hPT a ≠ a ∧ T.pi hPT b ≠ b ∧
    ∃ (g_ab : H0 T hPT × CumZ T hPT n) (hh : pi0 T hPT (T.mul a b) g_ab.1),
      A_stage T hPT w0 n (T.mul a b) (g_ab.1, liftZ T hPT n g_ab.2) ∧
      ((p.1 = a ∧ p.2 = ((splitPi0 T hPT a b g_ab.1 hh).1, zBasis T hPT ⟨n + 1, (a, b, g_ab)⟩)) ∨
       (p.1 = b ∧ p.2 = ((splitPi0 T hPT a b g_ab.1 hh).2,
         (ZGroup T hPT).add (liftZ T hPT n g_ab.2)
           ((ZGroup T hPT).neg (zBasis T hPT ⟨n + 1, (a, b, g_ab)⟩)))))

/-- Unified stage-reduction lemma: reduces `A_raw (n + 1)` lists with level-`(n + 1)`-zero sum
    down to `A_stage n` (possibly after multiplying `v` by an idempotent in `F(w0)`). -/
theorem reduce_stage {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t) (n : Nat)
    {v : τ} (hno : NoRegT0Div T hPT w0 v)
    {xs : List (τ × GSpace T hPT)} {g : GSpace T hPT}
    (hxs : HasProdSum T (GGroup T hPT).toAbGroup xs v g)
    (hraw : ∀ p, p ∈ xs → A_raw T hPT w0 (n + 1) p.1 p.2)
    (hg_lvl : ∀ c : Coord T hPT, c.1 = n + 1 → g.2.1 c = 0) :
    A_stage T hPT w0 n v g ∨
    ∃ f : τ, T.mul f f = f ∧ T.mul f w0 = w0 ∧ A_stage T hPT w0 n (T.mul f v) g := by
  -- Helper: any regular element in `xs` must be in `T1` (hence has `z = 0`).
  have hreg_inT1 : ∀ ys : List (τ × GSpace T hPT), HasProdSum T (GGroup T hPT).toAbGroup ys v g →
      ∀ q, q ∈ ys → T.pi hPT q.1 = q.1 → inT1Abs T hPT w0 q.1 := by
    intro ys hys q hq hqreg
    apply Classical.byContradiction
    intro hnotT1
    rcases hys.mem_divides hq with heq | ⟨y, hy⟩
    · exact (hno q.1 hqreg hnotT1).1 heq.symm
    · exact (hno q.1 hqreg hnotT1).2 y hy.symm
  -- Helper: `listZSum` for a level-(n+1) coordinate `c = ⟨n+1, (r, t, g_rt)⟩` with `T.pi r = r` (Substep ii)
  have hno_sub2 : ∀ ys : List (τ × GSpace T hPT), HasProdSum T (GGroup T hPT).toAbGroup ys v g →
      (∀ q, q ∈ ys → A_raw T hPT w0 (n + 1) q.1 q.2) →
      ∀ p, p ∈ ys → ¬ isSub2 T hPT w0 n p := by
    intro ys hys hyraw p hp hsub2
    obtain ⟨hp_N, r, hr_reg, hr_T0, g_rt, hh, hp2⟩ := hsub2
    let c : Coord T hPT := ⟨n + 1, (r, p.1, g_rt)⟩
    have hcoord_elem : ∀ q, q ∈ ys →
        (q.2.2.1 c = 0) ∨ (q.1 = p.1 ∧ q.2.2.1 c = 1) := by
      intro q hq
      rcases hyraw q hq with ⟨hqreg, hA⟩ | ⟨_, hcases⟩
      · left; rw [hA.2.1 (hreg_inT1 ys hys q hq hqreg)]; rfl
      · rcases hcases with hAn | ⟨_, _, g_rt', hArt', _, hq2, _⟩ | ⟨r', _, _, g_rt', _, hq2⟩ |
          ⟨a, b, haN, _, g_ab, _, _, ⟨_, hq2⟩ | ⟨_, hq2⟩⟩
        · left; exact A_stage_level_le T hPT w0 hAn c (Nat.lt_succ_self n)
        · left; rw [hq2]; exact A_stage_level_le T hPT w0 hArt' c (Nat.lt_succ_self n)
        · rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
          by_cases heq : c = ⟨n + 1, (r', q.1, g_rt')⟩
          · right
            have hpair : (r, p.1, g_rt) = (r', q.1, g_rt') := by
              have := Sigma.mk.inj heq
              exact eq_of_heq this.2
            have hq1 : q.1 = p.1 := (congrArg (fun x => x.2.1) hpair).symm
            exact ⟨hq1, by simp [heq]⟩
          · left; simp [heq]
        · left; rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
          have hne : c ≠ ⟨n + 1, (a, b, g_ab)⟩ := by
            intro heq
            have hpair : (r, p.1, g_rt) = (a, b, g_ab) := eq_of_heq (Sigma.mk.inj heq).2
            have hra : r = a := congrArg Prod.fst hpair
            rw [← hra] at haN; exact haN hr_reg
          simp [hne]
        · left; rw [hq2]
          change ((liftZ T hPT n g_ab.2).1 c +
            (coordOrd T hPT c - (zBasis T hPT ⟨n + 1, (a, b, g_ab)⟩).1 c) % coordOrd T hPT c) % coordOrd T hPT c = 0
          rw [liftZ_level_gt T hPT n g_ab.2 c (Nat.lt_succ_self n)]
          have hne : c ≠ ⟨n + 1, (a, b, g_ab)⟩ := by
            intro heq
            have hpair : (r, p.1, g_rt) = (a, b, g_ab) := eq_of_heq (Sigma.mk.inj heq).2
            have hra : r = a := congrArg Prod.fst hpair
            rw [← hra] at haN; exact haN hr_reg
          dsimp only [zBasis, DirectSumCyclic.basis]
          simp [hne, Nat.mod_self]
    have hsum_le : ∀ zs : List (τ × GSpace T hPT),
        (∀ q, q ∈ zs → q.2.2.1 c = 0 ∨ (q.1 = p.1 ∧ q.2.2.1 c = 1)) →
        listZSum T hPT c zs ≤ countP (fun q => q.1 = p.1) zs := by
      intro zs
      induction zs with
      | nil => intro _; simp [listZSum, countP]
      | cons q qs ih =>
        intro hqall
        simp only [listZSum, countP]
        have ih' := ih (fun u hu => hqall u (List.Mem.tail _ hu))
        rcases hqall q (List.Mem.head _) with h0 | ⟨hq1, h1⟩
        · rw [h0]; omega
        · rw [h1]; simp only [hq1, ↓reduceIte]; omega
    have hsum_pos : ∀ zs : List (τ × GSpace T hPT), p ∈ zs → p.2.2.1 c = 1 → 1 ≤ listZSum T hPT c zs := by
      intro zs
      induction zs with
      | nil => intro h; cases h
      | cons q qs ih =>
        intro hmem hp1
        simp only [listZSum]
        cases hmem with
        | head => omega
        | tail _ hm => have := ih hm hp1; omega
    have hp1 : p.2.2.1 c = 1 := by
      rw [hp2]; dsimp only [zBasis, DirectSumCyclic.basis]; simp [c]
    have hpos := hsum_pos ys hp hp1
    have hle := hsum_le ys hcoord_elem
    have hlt_min := count_lt_minIdx hT1_reg hno hys hp_N
    have hlt_ord : listZSum T hPT c ys < coordOrd T hPT c := by
      have h1 : T.minIdx hPT p.1 < coordOrd T hPT c := by
        change T.minIdx hPT p.1 < max (T.minIdx hPT r) (T.minIdx hPT p.1) + 2
        have := Nat.le_max_right (T.minIdx hPT r) (T.minIdx hPT p.1)
        omega
      omega
    have hgz := hys.zcoord c
    rw [hg_lvl c rfl, Nat.mod_eq_of_lt hlt_ord] at hgz
    omega
  -- Pass 2: Eliminate all Substep (iii) elements by strong induction on `countP (isSub3 ...) ys`!
  have helim_sub3 : ∀ k : Nat, ∀ ys : List (τ × GSpace T hPT),
      HasProdSum T (GGroup T hPT).toAbGroup ys v g →
      (∀ q, q ∈ ys → A_raw T hPT w0 (n + 1) q.1 q.2) →
      countP (isSub3 T hPT w0 n) ys ≤ k →
      ∃ zs : List (τ × GSpace T hPT),
        HasProdSum T (GGroup T hPT).toAbGroup zs v g ∧
        (∀ q, q ∈ zs → A_raw T hPT w0 (n + 1) q.1 q.2) ∧
        (∀ q, q ∈ zs → ¬ isSub2 T hPT w0 n q) ∧
        (∀ q, q ∈ zs → ¬ isSub3 T hPT w0 n q) := by
    intro k
    induction k with
    | zero =>
      intro ys hys hyraw hk
      refine ⟨ys, hys, hyraw, hno_sub2 ys hys hyraw, fun q hq hsub3 => ?_⟩
      have := countP_pos_of_mem hq hsub3
      omega
    | succ k ih =>
      intro ys hys hyraw hk
      by_cases hex : ∃ p, p ∈ ys ∧ isSub3 T hPT w0 n p
      · obtain ⟨p, hp, hsub3⟩ := hex
        obtain ⟨_, a, b, haN, hbN, g_ab, hh, hAab, hbranch⟩ := hsub3
        let c : Coord T hPT := ⟨n + 1, (a, b, g_ab)⟩
        let pL : τ × GSpace T hPT := (a, ((splitPi0 T hPT a b g_ab.1 hh).1, zBasis T hPT c))
        let pR : τ × GSpace T hPT := (b, ((splitPi0 T hPT a b g_ab.1 hh).2,
          (ZGroup T hPT).add (liftZ T hPT n g_ab.2) ((ZGroup T hPT).neg (zBasis T hPT c))))
        have hord_c : coordOrd T hPT c = max (T.minIdx hPT a) (T.minIdx hPT b) + 2 := rfl
        have hpL_z : pL.2.2.1 c = 1 := by dsimp only [pL, zBasis, DirectSumCyclic.basis]; simp [c]
        have hpR_z : pR.2.2.1 c = coordOrd T hPT c - 1 := by
          dsimp only [pR]
          change ((liftZ T hPT n g_ab.2).1 c +
            (coordOrd T hPT c - (zBasis T hPT c).1 c) % coordOrd T hPT c) % coordOrd T hPT c = coordOrd T hPT c - 1
          rw [liftZ_level_gt T hPT n g_ab.2 c (Nat.lt_succ_self n), Nat.zero_add]
          have h1 : (zBasis T hPT c).1 c = 1 := by dsimp only [zBasis, DirectSumCyclic.basis]; simp
          rw [h1, Nat.mod_mod]
          have hge2 := coordOrd_ge2 T hPT c
          exact Nat.mod_eq_of_lt (by omega)
        -- Every q ∈ ys has q.2.2.1 c = 0, OR (q = pL), OR (q = pR)!
        have hq_c : ∀ q, q ∈ ys →
            (q.2.2.1 c = 0 ∧ q ≠ pL ∧ q ≠ pR) ∨ q = pL ∨ q = pR := by
          intro q hq
          by_cases hqL : q = pL
          · exact Or.inr (Or.inl hqL)
          · by_cases hqR : q = pR
            · exact Or.inr (Or.inr hqR)
            · left; refine ⟨?_, hqL, hqR⟩
              rcases hyraw q hq with ⟨hqreg, hA⟩ | ⟨_, hcases⟩
              · rw [hA.2.1 (hreg_inT1 ys hys q hq hqreg)]; rfl
              · rcases hcases with hAn | ⟨_, _, g_rt', hArt', _, hq2, _⟩ | ⟨r', hr'reg, _, g_rt', _, hq2⟩ |
                  ⟨a', b', _, _, g_ab', hh', _, ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩⟩
                · exact A_stage_level_le T hPT w0 hAn c (Nat.lt_succ_self n)
                · rw [hq2]; exact A_stage_level_le T hPT w0 hArt' c (Nat.lt_succ_self n)
                · rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
                  have hne : c ≠ ⟨n + 1, (r', q.1, g_rt')⟩ := by
                    intro heq
                    have hpair : (a, b, g_ab) = (r', q.1, g_rt') := eq_of_heq (Sigma.mk.inj heq).2
                    have har : a = r' := congrArg Prod.fst hpair
                    rw [har] at haN; exact haN hr'reg
                  simp [hne]
                · rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
                  have hne : c ≠ ⟨n + 1, (a', b', g_ab')⟩ := by
                    intro heq
                    have hpair : (a, b, g_ab) = (a', b', g_ab') := eq_of_heq (Sigma.mk.inj heq).2
                    have haeq : a = a' := congrArg Prod.fst hpair
                    have hbeq : b = b' := congrArg (fun x => x.2.1) hpair
                    have hgeq : g_ab = g_ab' := congrArg (fun x => x.2.2) hpair
                    subst haeq; subst hbeq; subst hgeq
                    exact hqL (Prod.ext hq1 hq2)
                  simp [hne]
                · rw [hq2]
                  change ((liftZ T hPT n g_ab'.2).1 c +
                    (coordOrd T hPT c - (zBasis T hPT ⟨n + 1, (a', b', g_ab')⟩).1 c) % coordOrd T hPT c) % coordOrd T hPT c = 0
                  rw [liftZ_level_gt T hPT n g_ab'.2 c (Nat.lt_succ_self n)]
                  have hne : c ≠ ⟨n + 1, (a', b', g_ab')⟩ := by
                    intro heq
                    have hpair : (a, b, g_ab) = (a', b', g_ab') := eq_of_heq (Sigma.mk.inj heq).2
                    have haeq : a = a' := congrArg Prod.fst hpair
                    have hbeq : b = b' := congrArg (fun x => x.2.1) hpair
                    have hgeq : g_ab = g_ab' := congrArg (fun x => x.2.2) hpair
                    subst haeq; subst hbeq; subst hgeq
                    exact hqR (Prod.ext hq1 hq2)
                  dsimp only [zBasis, DirectSumCyclic.basis]
                  simp [hne, Nat.mod_self]
        have hpL_ne_pR : pL ≠ pR := by
          intro heq
          have hz := congrArg (fun q => q.2.2.1 c) heq
          rw [hpL_z, hpR_z] at hz
          have hge3 : 3 ≤ coordOrd T hPT c := by
            rw [hord_c]
            have := T.minIdx_pos hPT a
            have := Nat.le_max_left (T.minIdx hPT a) (T.minIdx hPT b)
            omega
          omega
        -- Express listZSum c ys = ca + cb * (ord c - 1)
        have hsum_eq : ∀ zs : List (τ × GSpace T hPT),
            (∀ q, q ∈ zs → (q.2.2.1 c = 0 ∧ q ≠ pL ∧ q ≠ pR) ∨ q = pL ∨ q = pR) →
            listZSum T hPT c zs =
              countP (fun q => q = pL) zs + countP (fun q => q = pR) zs * (coordOrd T hPT c - 1) := by
          intro zs
          induction zs with
          | nil => intro _; simp [listZSum, countP]
          | cons q qs ih =>
            intro hqall
            simp only [listZSum, countP]
            have ih' := ih (fun u hu => hqall u (List.Mem.tail _ hu))
            rcases hqall q (List.Mem.head _) with ⟨h0, hneL, hneR⟩ | rfl | rfl
            · rw [h0, ih']; simp [hneL, hneR]
            · rw [hpL_z, ih']; simp [hpL_ne_pR]; omega
            · rw [hpR_z, ih']; simp [hpL_ne_pR.symm, Nat.add_mul, Nat.one_mul]; omega
        have hca_le : countP (fun q => q = pL) ys ≤ countP (fun q => q.1 = a) ys := by
          have hmono : ∀ zs : List (τ × GSpace T hPT),
              countP (fun q => q = pL) zs ≤ countP (fun q => q.1 = a) zs := by
            intro zs; induction zs with
            | nil => exact Nat.le_refl 0
            | cons q qs iqz =>
              simp only [countP]
              by_cases hq : q = pL
              · subst hq; simp [pL]; exact iqz
              · simp [hq]; omega
          exact hmono ys
        have hcb_le : countP (fun q => q = pR) ys ≤ countP (fun q => q.1 = b) ys := by
          have hmono : ∀ zs : List (τ × GSpace T hPT),
              countP (fun q => q = pR) zs ≤ countP (fun q => q.1 = b) zs := by
            intro zs; induction zs with
            | nil => exact Nat.le_refl 0
            | cons q qs iqz =>
              simp only [countP]
              by_cases hq : q = pR
              · subst hq; simp [pR]; exact iqz
              · simp [hq]; omega
          exact hmono ys
        have hca_lt : countP (fun q => q = pL) ys < coordOrd T hPT c := by
          have := count_lt_minIdx hT1_reg hno hys haN
          have := Nat.le_max_left (T.minIdx hPT a) (T.minIdx hPT b)
          rw [hord_c]; omega
        have hcb_lt : countP (fun q => q = pR) ys < coordOrd T hPT c := by
          have := count_lt_minIdx hT1_reg hno hys hbN
          have := Nat.le_max_right (T.minIdx hPT a) (T.minIdx hPT b)
          rw [hord_c]; omega
        have hmod0 : (countP (fun q => q = pL) ys + countP (fun q => q = pR) ys * (coordOrd T hPT c - 1)) %
            coordOrd T hPT c = 0 := by
          rw [← hsum_eq ys hq_c, ← hys.zcoord c, hg_lvl c rfl]
        have hca_eq_cb : countP (fun q => q = pL) ys = countP (fun q => q = pR) ys :=
          mod_sub_zero_eq hca_lt hcb_lt hmod0
        have hca_pos : 1 ≤ countP (fun q => q = pL) ys := by
          rcases hbranch with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
          · exact countP_pos_of_mem hp (Prod.ext hp1 hp2)
          · rw [hca_eq_cb]; exact countP_pos_of_mem hp (Prod.ext hp1 hp2)
        have hcb_pos : 1 ≤ countP (fun q => q = pR) ys := by rw [← hca_eq_cb]; exact hca_pos
        -- Both pL and pR are in ys! Extract pL, then extract pR, and replace by pAB!
        obtain ⟨_, hpL_mem, rfl⟩ := exists_mem_of_countP_pos hca_pos
        let pAB : τ × GSpace T hPT := (T.mul a b, (g_ab.1, liftZ T hPT n g_ab.2))
        have hpL_sub3 : isSub3 T hPT w0 n pL :=
          ⟨haN, a, b, haN, hbN, g_ab, hh, hAab, Or.inl ⟨rfl, rfl⟩⟩
        have hpR_sub3 : isSub3 T hPT w0 n pR :=
          ⟨hbN, a, b, haN, hbN, g_ab, hh, hAab, Or.inr ⟨rfl, rfl⟩⟩
        have hpAB_not_sub3 : ¬ isSub3 T hPT w0 n pAB := by
          intro h3
          obtain ⟨_, a', b', _, _, g_ab', hh', _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ := h3
          · have hzc := congrArg (fun q => q.2.1 ⟨n + 1, (a', b', g_ab')⟩) h2
            rw [liftZ_level_gt T hPT n g_ab.2 _ (Nat.lt_succ_self n)] at hzc
            dsimp only [zBasis, DirectSumCyclic.basis] at hzc
            simp at hzc
          · have hzc := congrArg (fun q => q.2.1 ⟨n + 1, (a', b', g_ab')⟩) h2
            rw [liftZ_level_gt T hPT n g_ab.2 _ (Nat.lt_succ_self n)] at hzc
            change 0 = ((liftZ T hPT n g_ab'.2).1 ⟨n + 1, (a', b', g_ab')⟩ +
              (coordOrd T hPT ⟨n + 1, (a', b', g_ab')⟩ -
                (zBasis T hPT ⟨n + 1, (a', b', g_ab')⟩).1 ⟨n + 1, (a', b', g_ab')⟩) %
                coordOrd T hPT ⟨n + 1, (a', b', g_ab')⟩) % coordOrd T hPT ⟨n + 1, (a', b', g_ab')⟩ at hzc
            rw [liftZ_level_gt T hPT n g_ab'.2 _ (Nat.lt_succ_self n), Nat.zero_add] at hzc
            have h1 : (zBasis T hPT ⟨n + 1, (a', b', g_ab')⟩).1 ⟨n + 1, (a', b', g_ab')⟩ = 1 := by
              dsimp only [zBasis, DirectSumCyclic.basis]; simp
            rw [h1, Nat.mod_mod] at hzc
            have hge2 := coordOrd_ge2 T hPT ⟨n + 1, (a', b', g_ab')⟩
            rw [Nat.mod_eq_of_lt (by omega)] at hzc
            omega
        have hpL_plus_pR : (GGroup T hPT).add pL.2 pR.2 = pAB.2 := by
          apply Prod.ext
          · exact (splitPi0_spec T hPT a b g_ab.1 hh).2.2
          · change (ZGroup T hPT).add (zBasis T hPT c)
              ((ZGroup T hPT).add (liftZ T hPT n g_ab.2) ((ZGroup T hPT).neg (zBasis T hPT c))) = liftZ T hPT n g_ab.2
            rw [(ZGroup T hPT).add_comm (liftZ T hPT n g_ab.2), ← (ZGroup T hPT).add_assoc,
                (ZGroup T hPT).add_right_neg, (ZGroup T hPT).zero_add]
        have hpAB_raw : A_raw T hPT w0 (n + 1) pAB.1 pAB.2 := by
          by_cases hab_reg : T.pi hPT (T.mul a b) = T.mul a b
          · left
            refine ⟨hab_reg, hh, fun ht1 => A_stage_inT1_z_zero T hPT w0 hT1_reg ht1 hAab,
              fun c' hc' => liftZ_level_gt T hPT n g_ab.2 c' (Nat.lt_of_le_of_lt (Nat.le_succ n) hc')⟩
          · right; exact ⟨hab_reg, Or.inl hAab⟩
        rcases hys.extract hpL_mem with ⟨rfl, _, _⟩ | ⟨ys1, ty1, gy1, hys1, hty1, hgy1, _, hsub1, hcnt1⟩
        · exfalso; simp [countP, hpL_ne_pR] at hcb_pos
        · have hpR_in_ys1 : pR ∈ ys1 := by
            have hc1 := hcnt1 (fun q => q = pR)
            simp only [hpL_ne_pR, ↓reduceIte, Nat.add_zero] at hc1
            rw [hc1] at hcb_pos
            obtain ⟨q, hq, rfl⟩ := exists_mem_of_countP_pos hcb_pos
            exact hq
          rcases hys1.extract hpR_in_ys1 with ⟨rfl, rfl, rfl⟩ | ⟨ys2, ty2, gy2, hys2, hty2, hgy2, _, hsub2, hcnt2⟩
          · -- ys had just pL and pR, so v = a * b and g = pAB.2!
            apply ih [pAB]
            · rw [hty1, hgy1, hpL_plus_pR]; exact HasProdSum.single pAB.1 pAB.2
            · intro q hq; cases hq with | head => exact hpAB_raw | tail _ h' => cases h'
            · simp [countP, hpAB_not_sub3]
          · -- Replace pL, pR by pAB :: ys2!
            apply ih (pAB :: ys2)
            · have hv_eq : v = T.mul pAB.1 ty2 := by
                rw [hty1, hty2, ← T.mul_assoc]
              have hg_eq : g = (GGroup T hPT).add pAB.2 gy2 := by
                rw [hgy1, hgy2, ← (GGroup T hPT).add_assoc, hpL_plus_pR]
              rw [hv_eq, hg_eq]
              exact HasProdSum.cons pAB.1 pAB.2 hys2
            · intro q hq
              cases hq with
              | head => exact hpAB_raw
              | tail _ hq2 => exact hyraw q (hsub1 q (hsub2 q hq2))
            · have hc1 := hcnt1 (isSub3 T hPT w0 n)
              have hc2 := hcnt2 (isSub3 T hPT w0 n)
              simp only [hpL_sub3, hpR_sub3, ↓reduceIte] at hc1 hc2
              simp only [countP, hpAB_not_sub3, ↓reduceIte, Nat.zero_add]
              omega
      · refine ⟨ys, hys, hyraw, hno_sub2 ys hys hyraw, fun q hq hsub3 => hex ⟨q, hq, hsub3⟩⟩
  obtain ⟨zs, hzs, hzraw, hz_no2, hz_no3⟩ :=
    helim_sub3 (countP (isSub3 T hPT w0 n) xs) xs hxs hraw (Nat.le_refl _)
  -- Pass 3: Every q ∈ zs is either regular (in T1, so in A_stage n), or in A_stage n, or Substep (i)!
  have helim_sub1 : ∀ ws : List (τ × GSpace T hPT), ∀ u : τ, ∀ gu : GSpace T hPT,
      HasProdSum T (GGroup T hPT).toAbGroup ws u gu →
      (∀ q, q ∈ ws → A_stage T hPT w0 n q.1 q.2 ∨
        ∃ r : τ, inT1Abs T hPT w0 r ∧ ∃ g_rt : GSpace T hPT,
          A_stage T hPT w0 n (T.mul r q.1) g_rt ∧
          pi0 T hPT q.1 q.2.1 ∧ q.2.2 = g_rt.2 ∧
          pi0 T hPT r ((H0Group T hPT).add g_rt.1 ((H0Group T hPT).neg q.2.1))) →
      A_stage T hPT w0 n u gu ∨
      ∃ f : τ, T.mul f f = f ∧ T.mul f w0 = w0 ∧ A_stage T hPT w0 n (T.mul f u) gu := by
    intro ws u gu hws
    induction hws with
    | single t gt =>
      intro hq
      rcases hq (t, gt) (List.Mem.head _) with hAn | ⟨r, hrT1, g_rt, hArt, _, hgt2, hpir⟩
      · exact Or.inl hAn
      · obtain ⟨r_inv, hr_inv_T1, hr_mul, hr_neg⟩ := exists_T1_inv T hPT hrT1 hT1_reg
        have hr_inv_A : A_stage T hPT w0 n r_inv ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1), (ZGroup T hPT).zero) := by
          apply AddClose.of_mem
          have hpi_inv : pi0 T hPT r_inv ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1)) := by
            have heq : (H0Group T hPT).neg ((H0Group T hPT).add g_rt.1 ((H0Group T hPT).neg gt.1))
                = (H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1) := by
              rw [(H0Group T hPT).neg_add, (H0Group T hPT).neg_neg, (H0Group T hPT).add_comm]
            rw [← heq]; exact hr_neg _ hpir
          cases n with
          | zero => exact Or.inl ⟨hT1_reg r_inv hr_inv_T1, hpi_inv, fun _ => rfl, fun _ _ => rfl⟩
          | succ m => exact Or.inl ⟨hT1_reg r_inv hr_inv_T1, hpi_inv, fun _ => rfl, fun _ _ => rfl⟩
        have hcomb := AddClose.add hr_inv_A hArt
        have hprod_eq : T.mul r_inv (T.mul r t) = T.mul (T.idem hPT r) t := by
          rw [← T.mul_assoc, T.mul_comm r_inv r, hr_mul]
        have hsum_eq : (GGroup T hPT).add ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1), (ZGroup T hPT).zero) g_rt = gt := by
          apply Prod.ext
          · change (H0Group T hPT).add ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1)) g_rt.1 = gt.1
            rw [(H0Group T hPT).add_assoc, (H0Group T hPT).add_left_neg, (H0Group T hPT).add_zero]
          · change (ZGroup T hPT).add (ZGroup T hPT).zero g_rt.2 = gt.2
            rw [(ZGroup T hPT).zero_add, hgt2]
        rw [hprod_eq, hsum_eq] at hcomb
        exact Or.inr ⟨T.idem hPT r, T.idem_idem hPT r, hrT1, hcomb⟩
    | @cons t gt rest u' gu' _ ih =>
      intro hq
      have hhead := hq (t, gt) (List.Mem.head _)
      have htail := ih (fun q hm => hq q (List.Mem.tail _ hm))
      -- Helper to lift one element
      have hhead' : A_stage T hPT w0 n t gt ∨
          ∃ f : τ, T.mul f f = f ∧ T.mul f w0 = w0 ∧ A_stage T hPT w0 n (T.mul f t) gt := by
        rcases hhead with hAn | ⟨r, hrT1, g_rt, hArt, _, hgt2, hpir⟩
        · exact Or.inl hAn
        · obtain ⟨r_inv, hr_inv_T1, hr_mul, hr_neg⟩ := exists_T1_inv T hPT hrT1 hT1_reg
          have hr_inv_A : A_stage T hPT w0 n r_inv ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1), (ZGroup T hPT).zero) := by
            apply AddClose.of_mem
            have hpi_inv : pi0 T hPT r_inv ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1)) := by
              have heq : (H0Group T hPT).neg ((H0Group T hPT).add g_rt.1 ((H0Group T hPT).neg gt.1))
                  = (H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1) := by
                rw [(H0Group T hPT).neg_add, (H0Group T hPT).neg_neg, (H0Group T hPT).add_comm]
              rw [← heq]; exact hr_neg _ hpir
            cases n with
            | zero => exact Or.inl ⟨hT1_reg r_inv hr_inv_T1, hpi_inv, fun _ => rfl, fun _ _ => rfl⟩
            | succ m => exact Or.inl ⟨hT1_reg r_inv hr_inv_T1, hpi_inv, fun _ => rfl, fun _ _ => rfl⟩
          have hcomb := AddClose.add hr_inv_A hArt
          have hprod_eq : T.mul r_inv (T.mul r t) = T.mul (T.idem hPT r) t := by
            rw [← T.mul_assoc, T.mul_comm r_inv r, hr_mul]
          have hsum_eq : (GGroup T hPT).add ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1), (ZGroup T hPT).zero) g_rt = gt := by
            apply Prod.ext
            · change (H0Group T hPT).add ((H0Group T hPT).add gt.1 ((H0Group T hPT).neg g_rt.1)) g_rt.1 = gt.1
              rw [(H0Group T hPT).add_assoc, (H0Group T hPT).add_left_neg, (H0Group T hPT).add_zero]
            · change (ZGroup T hPT).add (ZGroup T hPT).zero g_rt.2 = gt.2
              rw [(ZGroup T hPT).zero_add, hgt2]
          rw [hprod_eq, hsum_eq] at hcomb
          exact Or.inr ⟨T.idem hPT r, T.idem_idem hPT r, hrT1, hcomb⟩
      rcases hhead' with h1 | ⟨f₁, hf₁, hf₁w, h1⟩
      · rcases htail with h2 | ⟨f₂, hf₂, hf₂w, h2⟩
        · exact Or.inl (AddClose.add h1 h2)
        · refine Or.inr ⟨f₂, hf₂, hf₂w, ?_⟩
          have hcomb := AddClose.add h1 h2
          rw [← T.mul_assoc, T.mul_comm t f₂, T.mul_assoc] at hcomb
          exact hcomb
      · rcases htail with h2 | ⟨f₂, hf₂, hf₂w, h2⟩
        · refine Or.inr ⟨f₁, hf₁, hf₁w, ?_⟩
          have hcomb := AddClose.add h1 h2
          rw [T.mul_assoc] at hcomb
          exact hcomb
        · refine Or.inr ⟨T.mul f₁ f₂, ?_, ?_, ?_⟩
          · calc T.mul (T.mul f₁ f₂) (T.mul f₁ f₂)
              _ = T.mul (T.mul f₁ f₁) (T.mul f₂ f₂) := by
                rw [T.mul_assoc, ← T.mul_assoc f₂, T.mul_comm f₂ f₁, T.mul_assoc f₁ f₂, ← T.mul_assoc]
              _ = T.mul f₁ f₂ := by rw [hf₁, hf₂]
          · rw [T.mul_assoc, hf₂w, hf₁w]
          · have hcomb := AddClose.add h1 h2
            have heq : T.mul (T.mul f₁ t) (T.mul f₂ u') = T.mul (T.mul f₁ f₂) (T.mul t u') := by
              rw [T.mul_assoc, ← T.mul_assoc t, T.mul_comm t f₂, T.mul_assoc f₂ t, ← T.mul_assoc]
            rw [heq] at hcomb
            exact hcomb
  apply helim_sub1 zs v g hzs
  intro q hq
  rcases hzraw q hq with ⟨hqreg, hA⟩ | ⟨hqN, hcases⟩
  · left
    have hqT1 := hreg_inT1 zs hzs q hq hqreg
    apply AddClose.of_mem
    cases n with
    | zero => exact Or.inl ⟨hqreg, hA.1, hA.2.1, fun c _ => by rw [hA.2.1 hqT1]; rfl⟩
    | succ m => exact Or.inl ⟨hqreg, hA.1, hA.2.1, fun c _ => by rw [hA.2.1 hqT1]; rfl⟩
  · rcases hcases with hAn | hsub1 | hsub2 | hsub3
    · exact Or.inl hAn
    · exact Or.inr hsub1
    · exact False.elim (hz_no2 q hq ⟨hqN, hsub2⟩)
    · exact False.elim (hz_no3 q hq ⟨hqN, hsub3⟩)

/-- Main Invariant Theorem: BOTH `INV_A n` and `INV_B n` hold for all `n : Nat`! -/
theorem inv_holds {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {w0 : τ}
    (hw0 : T.pi hPT w0 ≠ w0) (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t) :
    ∀ n : Nat,
      (∀ g : GSpace T hPT, A_stage T hPT w0 n w0 g → g.2 ≠ (ZGroup T hPT).zero) ∧
      (∀ v : τ, BadV T hPT w0 v →
        ¬ A_stage T hPT w0 n v (xRep T hPT w0, zBasis T hPT ⟨0, w0⟩)) := by
  intro n
  induction n with
  | zero =>
    constructor
    · -- INV_A 0
      intro g ⟨xs, hxs, hPx⟩ hg0
      have hno := NoRegT0Div_w0 T hPT hw0
      -- At least one element of xs is non-regular (since T1 is closed under mul and w0 ∉ T1)!
      have hexN : ∃ p, p ∈ xs ∧ T.pi hPT p.1 ≠ p.1 := by
        apply Classical.byContradiction
        intro hnoN
        have hallT1 : ∀ p, p ∈ xs → inT1Abs T hPT w0 p.1 := by
          intro p hp
          have hpreg : T.pi hPT p.1 = p.1 := Classical.byContradiction (fun hne => hnoN ⟨p, hp, hne⟩)
          apply Classical.byContradiction
          intro hnotT1
          rcases hxs.mem_divides hp with heq | ⟨y, hy⟩
          · exact (hno p.1 hpreg hnotT1).1 heq.symm
          · exact (hno p.1 hpreg hnotT1).2 y hy.symm
        have hw0T1 : inT1Abs T hPT w0 w0 := by
          have hprodT1 : ∀ ys u gu, HasProdSum T (GGroup T hPT).toAbGroup ys u gu →
              (∀ p, p ∈ ys → inT1Abs T hPT w0 p.1) → inT1Abs T hPT w0 u := by
            intro ys u gu hys
            induction hys with
            | single t _ => intro h; exact h _ (List.Mem.head _)
            | cons t _ _ ih =>
              intro h
              rw [inT1Abs_mul]
              exact ⟨h _ (List.Mem.head _), ih (fun p hp => h p (List.Mem.tail _ hp))⟩
          exact hprodT1 xs w0 g hxs hallT1
        exact hw0 (hT1_reg w0 hw0T1)
      obtain ⟨p, hp, hpN⟩ := hexN
      let c : Coord T hPT := ⟨0, p.1⟩
      have hcoord_eq : ∀ q, q ∈ xs →
          (q.1 = p.1 ∧ q.2.2.1 c = 1) ∨ (q.1 ≠ p.1 ∧ q.2.2.1 c = 0) := by
        intro q hq
        rcases hPx q hq with ⟨hqreg, hA⟩ | ⟨_, hq2⟩
        · have hqT1 : inT1Abs T hPT w0 q.1 := by
            apply Classical.byContradiction; intro hnot
            rcases hxs.mem_divides hq with heq | ⟨y, hy⟩
            · exact (hno q.1 hqreg hnot).1 heq.symm
            · exact (hno q.1 hqreg hnot).2 y hy.symm
          right; refine ⟨fun heq => hpN (heq ▸ hqreg), ?_⟩
          rw [hA.2.1 hqT1]; rfl
        · rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
          by_cases hq1 : q.1 = p.1
          · left; exact ⟨hq1, by simp [c, hq1]⟩
          · right; refine ⟨hq1, ?_⟩
            have hne : c ≠ ⟨0, q.1⟩ := by
              intro heq; exact hq1 (eq_of_heq (Sigma.mk.inj heq).2).symm
            simp [hne]
      have hsum_eq : ∀ zs : List (τ × GSpace T hPT),
          (∀ q, q ∈ zs → (q.1 = p.1 ∧ q.2.2.1 c = 1) ∨ (q.1 ≠ p.1 ∧ q.2.2.1 c = 0)) →
          listZSum T hPT c zs = countP (fun q => q.1 = p.1) zs := by
        intro zs; induction zs with
        | nil => intro _; simp [listZSum, countP]
        | cons q qs ih =>
          intro hqall; simp only [listZSum, countP]
          have ih' := ih (fun u hu => hqall u (List.Mem.tail _ hu))
          rcases hqall q (List.Mem.head _) with ⟨h1, hz1⟩ | ⟨hne, hz0⟩
          · rw [hz1, ih']; simp [h1]
          · rw [hz0, ih']; simp [hne]
      have hpos : 1 ≤ countP (fun q => q.1 = p.1) xs := countP_pos_of_mem hp rfl
      have hlt : countP (fun q => q.1 = p.1) xs < coordOrd T hPT c := by
        have := count_lt_minIdx hT1_reg hno hxs hpN
        change countP (fun q => q.1 = p.1) xs < T.minIdx hPT p.1 + 2
        omega
      have hzc := hxs.zcoord c
      rw [hg0, hsum_eq xs hcoord_eq, Nat.mod_eq_of_lt hlt] at hzc
      change 0 = countP (fun q => q.1 = p.1) xs at hzc
      omega
    · -- INV_B 0
      intro v hv ⟨xs, hxs, hPx⟩
      obtain ⟨hvN, hv_notC, hno_v, _, hv_pi⟩ := hv
      -- Every non-regular q ∈ xs with q.1 ≠ w0 has count 0; and q.1 = w0 has count 1!
      have hcount_N : ∀ t : τ, T.pi hPT t ≠ t →
          countP (fun q => q.1 = t) xs = (by haveI := Classical.propDecidable; exact if t = w0 then 1 else 0) := by
        intro t htN
        let c : Coord T hPT := ⟨0, t⟩
        have hcoord_eq : ∀ q, q ∈ xs →
            (q.1 = t ∧ q.2.2.1 c = 1) ∨ (q.1 ≠ t ∧ q.2.2.1 c = 0) := by
          intro q hq
          rcases hPx q hq with ⟨hqreg, hA⟩ | ⟨_, hq2⟩
          · have hqT1 : inT1Abs T hPT w0 q.1 := by
              apply Classical.byContradiction; intro hnot
              rcases hxs.mem_divides hq with heq | ⟨y, hy⟩
              · exact (hno_v q.1 hqreg hnot).1 heq.symm
              · exact (hno_v q.1 hqreg hnot).2 y hy.symm
            right; refine ⟨fun heq => htN (heq ▸ hqreg), ?_⟩
            rw [hA.2.1 hqT1]; rfl
          · rw [hq2]; dsimp only [zBasis, DirectSumCyclic.basis]
            by_cases hq1 : q.1 = t
            · left; exact ⟨hq1, by simp [c, hq1]⟩
            · right; refine ⟨hq1, ?_⟩
              have hne : c ≠ ⟨0, q.1⟩ := by
                intro heq; exact hq1 (eq_of_heq (Sigma.mk.inj heq).2).symm
              simp [hne]
        have hsum_eq : ∀ zs : List (τ × GSpace T hPT),
            (∀ q, q ∈ zs → (q.1 = t ∧ q.2.2.1 c = 1) ∨ (q.1 ≠ t ∧ q.2.2.1 c = 0)) →
            listZSum T hPT c zs = countP (fun q => q.1 = t) zs := by
          intro zs; induction zs with
          | nil => intro _; simp [listZSum, countP]
          | cons q qs ih =>
            intro hqall; simp only [listZSum, countP]
            have ih' := ih (fun u hu => hqall u (List.Mem.tail _ hu))
            rcases hqall q (List.Mem.head _) with ⟨h1, hz1⟩ | ⟨hne, hz0⟩
            · rw [hz1, ih']; simp [h1]
            · rw [hz0, ih']; simp [hne]
        have hlt : countP (fun q => q.1 = t) xs < coordOrd T hPT c := by
          have := count_lt_minIdx hT1_reg hno_v hxs htN
          change countP (fun q => q.1 = t) xs < T.minIdx hPT t + 2
          omega
        have hzc := hxs.zcoord c
        rw [hsum_eq xs hcoord_eq, Nat.mod_eq_of_lt hlt] at hzc
        dsimp only [zBasis, DirectSumCyclic.basis] at hzc
        by_cases htw : t = w0
        · subst htw; simp [c] at hzc; simp [hzc.symm]
        · have hne : c ≠ ⟨0, w0⟩ := by
            intro heq; exact htw (eq_of_heq (Sigma.mk.inj heq).2)
          simp [hne] at hzc
          simp [htw, hzc.symm]
      have hw0_cnt : countP (fun q => q.1 = w0) xs = 1 := by
        have := hcount_N w0 hw0; simp at this; exact this
      obtain ⟨p, hp, hpw0⟩ := exists_mem_of_countP_pos (by rw [hw0_cnt]; exact Nat.le_refl 1)
      have hp2 : p.2 = (xRep T hPT w0, zBasis T hPT ⟨0, w0⟩) := by
        rcases hPx p hp with ⟨hreg, _⟩ | ⟨_, h2⟩
        · rw [hpw0] at hreg; exact False.elim (hw0 hreg)
        · rw [← hpw0]; exact h2
      rcases hxs.extract hp with ⟨_, hv_eq, _⟩ | ⟨ys, ty, gy, hys, hty, hgy, _, hsub, hcnt⟩
      · exact hv_notC (Or.inl (hv_eq.trans hpw0))
      · -- Every element of ys is in T1!
        have hys_T1 : ∀ q, q ∈ ys → inT1Abs T hPT w0 q.1 ∧ pi0 T hPT q.1 q.2.1 := by
          intro q hq
          have hq_mem := hsub q hq
          rcases hPx q hq_mem with ⟨hqreg, hA⟩ | ⟨hqN, _⟩
          · have hqT1 : inT1Abs T hPT w0 q.1 := by
              apply Classical.byContradiction; intro hnot
              rcases hxs.mem_divides hq_mem with heq | ⟨y, hy⟩
              · exact (hno_v q.1 hqreg hnot).1 heq.symm
              · exact (hno_v q.1 hqreg hnot).2 y hy.symm
            exact ⟨hqT1, hA.1⟩
          · exfalso
            by_cases hqw : q.1 = w0
            · have hc := hcnt (fun u => u.1 = w0)
              simp only [hpw0, ↓reduceIte] at hc
              have hqpos : 1 ≤ countP (fun u => u.1 = w0) ys :=
                countP_pos_of_mem (P := fun u => u.1 = w0) hq hqw
              omega
            · have hc := hcount_N q.1 hqN
              simp only [hqw, ↓reduceIte] at hc
              have hqpos : 1 ≤ countP (fun u => u.1 = q.1) xs :=
                countP_pos_of_mem (P := fun u => u.1 = q.1) hq_mem rfl
              omega
        -- Therefore ty ∈ T1 and pi0 ty gy.1!
        have hty_T1_pi0 : inT1Abs T hPT w0 ty ∧ pi0 T hPT ty gy.1 := by
          have haux : ∀ zs u gu, HasProdSum T (GGroup T hPT).toAbGroup zs u gu →
              (∀ q, q ∈ zs → inT1Abs T hPT w0 q.1 ∧ pi0 T hPT q.1 q.2.1) →
              inT1Abs T hPT w0 u ∧ pi0 T hPT u gu.1 := by
            intro zs u gu hzs
            induction hzs with
            | single a ga => intro h; exact h _ (List.Mem.head _)
            | cons a ga _ ih =>
              intro h
              have ⟨h1t, h1p⟩ := h _ (List.Mem.head _)
              have ⟨h2t, h2p⟩ := ih (fun q hm => h q (List.Mem.tail _ hm))
              exact ⟨(inT1Abs_mul T hPT w0 a _).2 ⟨h1t, h2t⟩, (pi0_mul T hPT a _ _).2 ⟨ga.1, _, h1p, h2p, rfl⟩⟩
          exact haux ys ty gy hys hys_T1
        -- From hgy: xRep w0 = xRep w0 + gy.1 → gy.1 = 0, so 0 ∈ pi0 ty, i.e. xRep ty ∈ K_{e(ty)}!
        have hgy1_zero : gy.1 = (H0Group T hPT).zero := by
          have h1 := congrArg Prod.fst hgy
          rw [hp2] at h1
          change xRep T hPT w0 = (H0Group T hPT).add (xRep T hPT w0) gy.1 at h1
          apply (H0Group T hPT).add_left_cancel (a := xRep T hPT w0)
          rw [(H0Group T hPT).add_zero]; exact h1.symm
        have hpi_ty0 : pi0 T hPT ty (H0Group T hPT).zero := by rw [← hgy1_zero]; exact hty_T1_pi0.2
        -- Evaluate pi0 ty 0 at d = e(ty): -(xRep ty)_{e(ty)} = 0 → ty * e(ty) = e(ty), so ty = e(ty)!
        let ety : IdemSub T := ⟨T.idem hPT ty, T.idem_idem hPT ty⟩
        have hcoord := hpi_ty0 ety (T.idem_idem hPT ty)
        rw [(H0Group T hPT).zero_add] at hcoord
        change (H0FactorGroup T hPT ety).neg ((xRep T hPT ty).1 ety) = (H0FactorGroup T hPT ety).zero at hcoord
        have hx0 : (xRep T hPT ty).1 ety = (H0FactorGroup T hPT ety).zero := by
          have := congrArg (H0FactorGroup T hPT ety).neg hcoord
          rw [(H0FactorGroup T hPT ety).neg_neg, (H0FactorGroup T hPT ety).neg_zero] at this
          exact this
        have hfst := congrArg (fun u => u.1.1) hx0
        unfold xRep at hfst
        have hde : T.mul ety.1 (T.idem hPT ty) = ety.1 := T.idem_idem hPT ty
        simp only [hde, ↓reduceDIte] at hfst
        change T.mul (T.pi hPT ty) (T.idem hPT ty) = T.idem hPT ty at hfst
        rw [hT1_reg ty hty_T1_pi0.1] at hfst
        have hty_eq_e : ty = T.idem hPT ty := by
          have hreg := hT1_reg ty hty_T1_pi0.1
          calc ty = T.mul ty (T.idem hPT ty) := hreg.symm
            _ = T.idem hPT ty := hfst
        -- Therefore v = w0 * ty = w0 * e(ty) = w0 (since ty ∈ T1!), contradicting ¬ Cset T w0 v!
        apply hv_notC
        left
        rw [hty, hpw0, hty_eq_e, T.mul_comm]
        exact hty_T1_pi0.1
  | succ n ih =>
    obtain ⟨ihA, ihB⟩ := ih
    constructor
    · -- INV_A (n + 1)
      intro g ⟨xs, hxs, hPx⟩ hg0
      have hno := NoRegT0Div_w0 T hPT hw0
      have hred := reduce_stage T hPT w0 hT1_reg n hno hxs hPx (fun c _ => by rw [hg0]; rfl)
      rcases hred with hAn | ⟨f, _, hfw, hAn⟩
      · exact ihA g hAn hg0
      · rw [hfw] at hAn; exact ihA g hAn hg0
    · -- INV_B (n + 1)
      intro v hv ⟨xs, hxs, hPx⟩
      have hred := reduce_stage T hPT w0 hT1_reg n hv.2.2.1 hxs hPx (fun c hc => by
        dsimp only [zBasis, DirectSumCyclic.basis]
        have hne : c ≠ ⟨0, w0⟩ := by intro heq; rw [heq] at hc; exact Nat.succ_ne_zero n hc.symm
        simp [hne])
      rcases hred with hAn | ⟨f, hf, hfw, hAn⟩
      · exact ihB v hv hAn
      · exact ihB (T.mul f v) (BadV_mul_idem hv hf hfw) hAn

/-! ### Section 4D: The Limit Homomorphism `Phi_T` (Bounded-Order Multiplication & Separation) -/

/-- The limit map `Phi_T t g ↔ ∃ n, A_stage n t g`. -/
def Phi_T {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (t : τ) (g : GSpace T hPT) : Prop :=
  ∃ n : Nat, A_stage T hPT w0 n t g

theorem Phi_T_nonempty_bounded {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (t : τ) :
    ∃ g : GSpace T hPT, Phi_T T hPT w0 t g ∧
      (GGroup T hPT).nsmul (T.minOrdG hPT t * (T.minIdx hPT t + 2)) g = (GGroup T hPT).zero := by
  by_cases hreg : T.pi hPT t = t
  · refine ⟨(xRep T hPT t, (ZGroup T hPT).zero),
      ⟨0, AddClose.of_mem (Or.inl ⟨hreg, pi0_xRep T hPT t, fun _ => rfl, fun _ _ => rfl⟩)⟩, ?_⟩
    rw [ProdPeriodicAbGroup.nsmul_eq]
    exact Prod.ext
      ((H0Group T hPT).nsmul_dvd ⟨T.minIdx hPT t + 2, rfl⟩ (xRep_nsmul_minOrdG T hPT t))
      ((ZGroup T hPT).nsmul_zero_elem _)
  · refine ⟨(xRep T hPT t, zBasis T hPT ⟨0, t⟩),
      ⟨0, AddClose.of_mem (Or.inr ⟨hreg, rfl⟩)⟩, ?_⟩
    rw [ProdPeriodicAbGroup.nsmul_eq]
    exact Prod.ext
      ((H0Group T hPT).nsmul_dvd ⟨T.minIdx hPT t + 2, rfl⟩ (xRep_nsmul_minOrdG T hPT t))
      ((ZGroup T hPT).nsmul_dvd ⟨T.minOrdG hPT t, Nat.mul_comm _ _⟩
        (DirectSumCyclic.basis_nsmul_ord (coordOrd T hPT) (coordOrd_ge2 T hPT) ⟨0, t⟩))

theorem Phi_T_add {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    {a b : τ} {g₁ g₂ : GSpace T hPT}
    (h1 : Phi_T T hPT w0 a g₁) (h2 : Phi_T T hPT w0 b g₂) :
    Phi_T T hPT w0 (T.mul a b) ((GGroup T hPT).add g₁ g₂) := by
  obtain ⟨n₁, hn₁⟩ := h1
  obtain ⟨n₂, hn₂⟩ := h2
  refine ⟨max n₁ n₂, AddClose.add
    (A_stage_mono T hPT w0 (Nat.le_max_left n₁ n₂) hn₁)
    (A_stage_mono T hPT w0 (Nat.le_max_right n₁ n₂) hn₂)⟩

theorem A_raw_of_reg {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (n : Nat) {r : τ} {g : GSpace T hPT} (hr : T.pi hPT r = r) (hA : A_reg T hPT w0 n r g) :
    A_raw T hPT w0 n r g := by
  cases n with
  | zero => exact Or.inl ⟨hr, hA⟩
  | succ m => exact Or.inl ⟨hr, hA⟩

theorem Phi_T_split_bounded {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) (w0 : τ)
    (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t)
    (a b : τ) (g : GSpace T hPT) (hg : Phi_T T hPT w0 (T.mul a b) g)
    {D : Nat} (hD1 : 1 ≤ D) (hDg : (GGroup T hPT).nsmul D g = (GGroup T hPT).zero) :
    let M := fact D * T.minOrdG hPT a * T.minOrdG hPT b * (max (T.minIdx hPT a) (T.minIdx hPT b) + 2)
    ∃ g₁ g₂ : GSpace T hPT, Phi_T T hPT w0 a g₁ ∧ Phi_T T hPT w0 b g₂ ∧
      (GGroup T hPT).add g₁ g₂ = g ∧
      (GGroup T hPT).nsmul M g₁ = (GGroup T hPT).zero ∧
      (GGroup T hPT).nsmul M g₂ = (GGroup T hPT).zero := by
  intro M
  obtain ⟨n, hn⟩ := hg
  have hpi : pi0 T hPT (T.mul a b) g.1 := A_stage_pi0 T hPT w0 hn
  have hDg1 : (H0Group T hPT).nsmul D g.1 = (H0Group T hPT).zero := by
    have := congrArg Prod.fst hDg; rw [ProdPeriodicAbGroup.nsmul_eq] at this; exact this
  have hDg2 : (ZGroup T hPT).nsmul D g.2 = (ZGroup T hPT).zero := by
    have := congrArg Prod.snd hDg; rw [ProdPeriodicAbGroup.nsmul_eq] at this; exact this
  let h₁ := (splitPi0 T hPT a b g.1 hpi).1
  let h₂ := (splitPi0 T hPT a b g.1 hpi).2
  have hsp := splitPi0_spec T hPT a b g.1 hpi
  have hord := splitPi0_order T hPT a b g.1 hpi hD1 hDg1
  have hMh1 : (H0Group T hPT).nsmul M h₁ = (H0Group T hPT).zero :=
    (H0Group T hPT).nsmul_dvd ⟨max (T.minIdx hPT a) (T.minIdx hPT b) + 2, rfl⟩ hord.1
  have hMh2 : (H0Group T hPT).nsmul M h₂ = (H0Group T hPT).zero :=
    (H0Group T hPT).nsmul_dvd ⟨max (T.minIdx hPT a) (T.minIdx hPT b) + 2, rfl⟩ hord.2
  have hD_dvd_M : D ∣ M := by
    have h1 : D ∣ fact D := dvd_fact hD1 (Nat.le_refl D)
    have h2 : fact D ∣ M := ⟨T.minOrdG hPT a * T.minOrdG hPT b * (max (T.minIdx hPT a) (T.minIdx hPT b) + 2), by
      simp only [M, Nat.mul_assoc]⟩
    exact Nat.dvd_trans h1 h2
  have hMg2 : (ZGroup T hPT).nsmul M g.2 = (ZGroup T hPT).zero :=
    (ZGroup T hPT).nsmul_dvd hD_dvd_M hDg2
  have hord_dvd_M : max (T.minIdx hPT a) (T.minIdx hPT b) + 2 ∣ M :=
    ⟨fact D * T.minOrdG hPT a * T.minOrdG hPT b, Nat.mul_comm _ _⟩
  obtain ⟨m, fz, hfz⟩ := exists_liftZ T hPT g.2
  let N := max n m
  let fz' := liftCum T hPT (Nat.le_max_right n m) fz
  have hfz' : liftZ T hPT N fz' = g.2 := by rw [liftZ_liftCum, hfz]
  have hAN : A_stage T hPT w0 N (T.mul a b) (g.1, liftZ T hPT N fz') := by
    rw [hfz']; exact A_stage_mono T hPT w0 (Nat.le_max_left n m) hn
  by_cases ha : T.pi hPT a = a
  · by_cases hb : T.pi hPT b = b
    · -- Case 1: both a, b regular
      by_cases ha1 : inT1Abs T hPT w0 a
      · by_cases hb1 : inT1Abs T hPT w0 b
        · have hg20 : g.2 = (ZGroup T hPT).zero :=
            A_stage_inT1_z_zero T hPT w0 hT1_reg ((inT1Abs_mul T hPT w0 a b).2 ⟨ha1, hb1⟩) hn
          refine ⟨(h₁, (ZGroup T hPT).zero), (h₂, (ZGroup T hPT).zero),
            ⟨0, AddClose.of_mem (Or.inl ⟨ha, hsp.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
            ⟨0, AddClose.of_mem (Or.inl ⟨hb, hsp.2.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
            Prod.ext hsp.2.2 (by change (ZGroup T hPT).add _ _ = g.2; rw [(ZGroup T hPT).zero_add, hg20]),
            by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 ((ZGroup T hPT).nsmul_zero_elem _),
            by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 ((ZGroup T hPT).nsmul_zero_elem _)⟩
        · refine ⟨(h₁, (ZGroup T hPT).zero), (h₂, g.2),
            ⟨0, AddClose.of_mem (Or.inl ⟨ha, hsp.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
            ⟨N, AddClose.of_mem (A_raw_of_reg T hPT w0 N hb ⟨hsp.2.1, fun h => False.elim (hb1 h),
              fun c hc => by rw [← hfz']; exact liftZ_level_gt T hPT N fz' c hc⟩)⟩,
            Prod.ext hsp.2.2 ((ZGroup T hPT).zero_add g.2),
            by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 ((ZGroup T hPT).nsmul_zero_elem _),
            by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 hMg2⟩
      · refine ⟨(h₁, g.2), (h₂, (ZGroup T hPT).zero),
          ⟨N, AddClose.of_mem (A_raw_of_reg T hPT w0 N ha ⟨hsp.1, fun h => False.elim (ha1 h),
            fun c hc => by rw [← hfz']; exact liftZ_level_gt T hPT N fz' c hc⟩)⟩,
          ⟨0, AddClose.of_mem (Or.inl ⟨hb, hsp.2.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
          Prod.ext hsp.2.2 ((ZGroup T hPT).add_zero g.2),
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 hMg2,
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 ((ZGroup T hPT).nsmul_zero_elem _)⟩
    · -- Case 2: a regular, b non-regular
      by_cases ha1 : inT1Abs T hPT w0 a
      · -- Subcase 2a: a ∈ T1 → Substep (i)
        have hdiff : (H0Group T hPT).add g.1 ((H0Group T hPT).neg h₂) = h₁ := by
          rw [← hsp.2.2, (H0Group T hPT).add_assoc, (H0Group T hPT).add_right_neg, (H0Group T hPT).add_zero]
        refine ⟨(h₁, (ZGroup T hPT).zero), (h₂, g.2),
          ⟨0, AddClose.of_mem (Or.inl ⟨ha, hsp.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
          ⟨n + 1, AddClose.of_mem (Or.inr ⟨hb, Or.inr (Or.inl ⟨a, ha1, g, hn, hsp.2.1, rfl, by rw [hdiff]; exact hsp.1⟩)⟩)⟩,
          Prod.ext hsp.2.2 ((ZGroup T hPT).zero_add g.2),
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 ((ZGroup T hPT).nsmul_zero_elem _),
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 hMg2⟩
      · -- Subcase 2b: a ∈ R ∩ T0 → Substep (ii)
        let c : Coord T hPT := ⟨N + 1, (a, b, (g.1, fz'))⟩
        let ec := zBasis T hPT c
        have hMec : (ZGroup T hPT).nsmul M ec = (ZGroup T hPT).zero :=
          (ZGroup T hPT).nsmul_dvd hord_dvd_M (DirectSumCyclic.basis_nsmul_ord (coordOrd T hPT) (coordOrd_ge2 T hPT) c)
        have hzlvl : ∀ c' : Coord T hPT, N + 1 < c'.1 → ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)).1 c' = 0 := by
          intro c' hc'
          change (g.2.1 c' + (coordOrd T hPT c' - ec.1 c') % coordOrd T hPT c') % coordOrd T hPT c' = 0
          rw [← hfz', liftZ_level_gt T hPT N fz' c' (Nat.lt_of_le_of_lt (Nat.le_succ N) hc')]
          have hne : c' ≠ c := by intro heq; rw [heq] at hc'; exact Nat.lt_irrefl _ hc'
          dsimp only [ec, zBasis, DirectSumCyclic.basis]
          simp [hne, Nat.mod_self]
        refine ⟨(h₁, (ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)), (h₂, ec),
          ⟨N + 1, AddClose.of_mem (Or.inl ⟨ha, hsp.1, fun h => False.elim (ha1 h), hzlvl⟩)⟩,
          ⟨N + 1, AddClose.of_mem (Or.inr ⟨hb, Or.inr (Or.inr (Or.inl ⟨a, ha, ha1, (g.1, fz'), hpi, rfl⟩))⟩)⟩,
          Prod.ext hsp.2.2 (by
            change (ZGroup T hPT).add ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)) ec = g.2
            rw [(ZGroup T hPT).add_assoc, (ZGroup T hPT).add_left_neg, (ZGroup T hPT).add_zero]),
          by
            rw [ProdPeriodicAbGroup.nsmul_eq]
            refine Prod.ext hMh1 ?_
            change (ZGroup T hPT).nsmul M ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)) = (ZGroup T hPT).zero
            rw [(ZGroup T hPT).nsmul_add, (ZGroup T hPT).nsmul_neg, hMg2, hMec,
                (ZGroup T hPT).neg_zero, (ZGroup T hPT).zero_add],
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 hMec⟩
  · by_cases hb : T.pi hPT b = b
    · -- Case 3: a non-regular, b regular (symmetric to Case 2!)
      by_cases hb1 : inT1Abs T hPT w0 b
      · have hdiff : (H0Group T hPT).add g.1 ((H0Group T hPT).neg h₁) = h₂ := by
          rw [← hsp.2.2, (H0Group T hPT).add_comm h₁ h₂, (H0Group T hPT).add_assoc,
              (H0Group T hPT).add_right_neg, (H0Group T hPT).add_zero]
        have hba : A_stage T hPT w0 n (T.mul b a) g := by rw [T.mul_comm b a]; exact hn
        refine ⟨(h₁, g.2), (h₂, (ZGroup T hPT).zero),
          ⟨n + 1, AddClose.of_mem (Or.inr ⟨ha, Or.inr (Or.inl ⟨b, hb1, g, hba, hsp.1, rfl, by rw [hdiff]; exact hsp.2.1⟩)⟩)⟩,
          ⟨0, AddClose.of_mem (Or.inl ⟨hb, hsp.2.1, fun _ => rfl, fun _ _ => rfl⟩)⟩,
          Prod.ext hsp.2.2 ((ZGroup T hPT).add_zero g.2),
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 hMg2,
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2 ((ZGroup T hPT).nsmul_zero_elem _)⟩
      · have hpi_ba : pi0 T hPT (T.mul b a) g.1 := by rw [T.mul_comm b a]; exact hpi
        let h₁' := (splitPi0 T hPT b a g.1 hpi_ba).1
        let h₂' := (splitPi0 T hPT b a g.1 hpi_ba).2
        have hsp' := splitPi0_spec T hPT b a g.1 hpi_ba
        have hord' := splitPi0_order T hPT b a g.1 hpi_ba hD1 hDg1
        have hM_eq : M = fact D * T.minOrdG hPT b * T.minOrdG hPT a * (max (T.minIdx hPT b) (T.minIdx hPT a) + 2) := by
          simp only [M]
          rw [Nat.mul_right_comm (fact D) (T.minOrdG hPT a) (T.minOrdG hPT b), Nat.max_comm]
        have hMh1' : (H0Group T hPT).nsmul M h₁' = (H0Group T hPT).zero := by
          rw [hM_eq]; exact (H0Group T hPT).nsmul_dvd ⟨max (T.minIdx hPT b) (T.minIdx hPT a) + 2, rfl⟩ hord'.1
        have hMh2' : (H0Group T hPT).nsmul M h₂' = (H0Group T hPT).zero := by
          rw [hM_eq]; exact (H0Group T hPT).nsmul_dvd ⟨max (T.minIdx hPT b) (T.minIdx hPT a) + 2, rfl⟩ hord'.2
        let c : Coord T hPT := ⟨N + 1, (b, a, (g.1, fz'))⟩
        let ec := zBasis T hPT c
        have hMec : (ZGroup T hPT).nsmul M ec = (ZGroup T hPT).zero := by
          rw [hM_eq]
          exact (ZGroup T hPT).nsmul_dvd ⟨fact D * T.minOrdG hPT b * T.minOrdG hPT a, Nat.mul_comm _ _⟩
            (DirectSumCyclic.basis_nsmul_ord (coordOrd T hPT) (coordOrd_ge2 T hPT) c)
        have hzlvl : ∀ c' : Coord T hPT, N + 1 < c'.1 → ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)).1 c' = 0 := by
          intro c' hc'
          change (g.2.1 c' + (coordOrd T hPT c' - ec.1 c') % coordOrd T hPT c') % coordOrd T hPT c' = 0
          rw [← hfz', liftZ_level_gt T hPT N fz' c' (Nat.lt_of_le_of_lt (Nat.le_succ N) hc')]
          have hne : c' ≠ c := by intro heq; rw [heq] at hc'; exact Nat.lt_irrefl _ hc'
          dsimp only [ec, zBasis, DirectSumCyclic.basis]
          simp [hne, Nat.mod_self]
        refine ⟨(h₂', ec), (h₁', (ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)),
          ⟨N + 1, AddClose.of_mem (Or.inr ⟨ha, Or.inr (Or.inr (Or.inl ⟨b, hb, hb1, (g.1, fz'), hpi_ba, rfl⟩))⟩)⟩,
          ⟨N + 1, AddClose.of_mem (Or.inl ⟨hb, hsp'.1, fun h => False.elim (hb1 h), hzlvl⟩)⟩,
          Prod.ext (by change (H0Group T hPT).add h₂' h₁' = g.1; rw [(H0Group T hPT).add_comm]; exact hsp'.2.2) (by
            change (ZGroup T hPT).add ec ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)) = g.2
            rw [(ZGroup T hPT).add_comm g.2, ← (ZGroup T hPT).add_assoc,
                (ZGroup T hPT).add_right_neg, (ZGroup T hPT).zero_add]),
          by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh2' hMec,
          by
            rw [ProdPeriodicAbGroup.nsmul_eq]
            refine Prod.ext hMh1' ?_
            change (ZGroup T hPT).nsmul M ((ZGroup T hPT).add g.2 ((ZGroup T hPT).neg ec)) = (ZGroup T hPT).zero
            rw [(ZGroup T hPT).nsmul_add, (ZGroup T hPT).nsmul_neg, hMg2, hMec,
                (ZGroup T hPT).neg_zero, (ZGroup T hPT).zero_add]⟩
    · -- Case 4: both a, b non-regular → Substep (iii)
      let c : Coord T hPT := ⟨N + 1, (a, b, (g.1, fz'))⟩
      let ec := zBasis T hPT c
      have hMec : (ZGroup T hPT).nsmul M ec = (ZGroup T hPT).zero :=
        (ZGroup T hPT).nsmul_dvd hord_dvd_M (DirectSumCyclic.basis_nsmul_ord (coordOrd T hPT) (coordOrd_ge2 T hPT) c)
      refine ⟨(h₁, ec), (h₂, (ZGroup T hPT).add (liftZ T hPT N fz') ((ZGroup T hPT).neg ec)),
        ⟨N + 1, AddClose.of_mem (Or.inr ⟨ha, Or.inr (Or.inr (Or.inr
          ⟨a, b, ha, hb, (g.1, fz'), hpi, hAN, Or.inl ⟨rfl, rfl⟩⟩))⟩)⟩,
        ⟨N + 1, AddClose.of_mem (Or.inr ⟨hb, Or.inr (Or.inr (Or.inr
          ⟨a, b, ha, hb, (g.1, fz'), hpi, hAN, Or.inr ⟨rfl, rfl⟩⟩))⟩)⟩,
        Prod.ext hsp.2.2 (by
          change (ZGroup T hPT).add ec ((ZGroup T hPT).add (liftZ T hPT N fz') ((ZGroup T hPT).neg ec)) = g.2
          rw [hfz', (ZGroup T hPT).add_comm g.2, ← (ZGroup T hPT).add_assoc,
              (ZGroup T hPT).add_right_neg, (ZGroup T hPT).zero_add]),
        by rw [ProdPeriodicAbGroup.nsmul_eq]; exact Prod.ext hMh1 hMec,
        by
          rw [ProdPeriodicAbGroup.nsmul_eq]
          refine Prod.ext hMh2 ?_
          change (ZGroup T hPT).nsmul M ((ZGroup T hPT).add (liftZ T hPT N fz') ((ZGroup T hPT).neg ec)) = (ZGroup T hPT).zero
          rw [hfz', (ZGroup T hPT).nsmul_add, (ZGroup T hPT).nsmul_neg, hMg2, hMec,
              (ZGroup T hPT).neg_zero, (ZGroup T hPT).zero_add]⟩

/-- Separation theorem for `Phi_T`: if `v ∉ Cset T w0` and `π(v) = π(w0)`, then `Phi_T w0 ≠ Phi_T v`. -/
theorem Phi_T_sep {τ : Type u} (T : CommSemigroup τ) (hPT : T.IsPeriodic) {w0 v : τ}
    (hw0 : T.pi hPT w0 ≠ w0) (hT1_reg : ∀ t, inT1Abs T hPT w0 t → T.pi hPT t = t)
    (hnotC : ¬ Cset T w0 v) (hpi : T.pi hPT v = T.pi hPT w0) :
    ¬ (∀ g : GSpace T hPT, Phi_T T hPT w0 w0 g ↔ Phi_T T hPT w0 v g) := by
  intro heq
  have hinv := inv_holds T hPT hw0 hT1_reg
  -- Helper: if Phi_T v contains any element with z = 0, contradiction with INV_A!
  have hno_z0 : ∀ g : GSpace T hPT, Phi_T T hPT w0 v g → g.2 ≠ (ZGroup T hPT).zero := by
    intro g hgv
    obtain ⟨n, hn⟩ := (heq g).2 hgv
    exact (hinv n).1 g hn
  -- Helper: if r ∈ R ∩ T0 equals or divides u, then Phi_T u contains an element with z = 0!
  have hregT0_has_z0 : ∀ u : τ, ¬ NoRegT0Div T hPT w0 u →
      ∃ g : GSpace T hPT, Phi_T T hPT w0 u g ∧ g.2 = (ZGroup T hPT).zero := by
    intro u hnot
    have hex : ∃ r : τ, T.pi hPT r = r ∧ ¬ inT1Abs T hPT w0 r ∧ (r = u ∨ ∃ y, T.mul r y = u) := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro r hr hrT0
      exact ⟨fun h => hno ⟨r, hr, hrT0, Or.inl h⟩, fun y hy => hno ⟨r, hr, hrT0, Or.inr ⟨y, hy⟩⟩⟩
    obtain ⟨r, hr_reg, hr_T0, rfl | ⟨y, rfl⟩⟩ := hex
    · exact ⟨(xRep T hPT r, (ZGroup T hPT).zero),
        ⟨0, AddClose.of_mem (Or.inl ⟨hr_reg, pi0_xRep T hPT r, fun h => False.elim (hr_T0 h), fun _ _ => rfl⟩)⟩, rfl⟩
    · obtain ⟨gy, hgy, _⟩ := Phi_T_nonempty_bounded T hPT w0 y
      obtain ⟨m, fz, hfz⟩ := exists_liftZ T hPT ((ZGroup T hPT).neg gy.2)
      have hr_mem : Phi_T T hPT w0 r (xRep T hPT r, (ZGroup T hPT).neg gy.2) :=
        ⟨m, AddClose.of_mem (A_raw_of_reg T hPT w0 m hr_reg ⟨pi0_xRep T hPT r, fun h => False.elim (hr_T0 h),
          fun c hc => by rw [← hfz]; exact liftZ_level_gt T hPT m fz c hc⟩)⟩
      exact ⟨(GGroup T hPT).add (xRep T hPT r, (ZGroup T hPT).neg gy.2) gy,
        Phi_T_add T hPT w0 hr_mem hgy, (ZGroup T hPT).add_left_neg gy.2⟩
  -- Check if BadV holds for v!
  by_cases hv_reg : T.pi hPT v = v
  · -- v is regular; since π(v) = π(w0) and w0 is non-regular, v ∉ T1!
    have hv_T0 : ¬ inT1Abs T hPT w0 v := by
      intro ht1
      apply hw0
      have hev : T.idem hPT v = T.idem hPT w0 := by rw [← T.idem_pi hPT v, hpi, T.idem_pi hPT w0]
      unfold inT1Abs at ht1
      rw [hev] at ht1
      unfold CommSemigroup.pi; rw [T.mul_comm]; exact ht1
    exact hno_z0 (xRep T hPT v, (ZGroup T hPT).zero)
      ⟨0, AddClose.of_mem (Or.inl ⟨hv_reg, pi0_xRep T hPT v, fun h => False.elim (hv_T0 h), fun _ _ => rfl⟩)⟩ rfl
  · by_cases hno_v : NoRegT0Div T hPT w0 v
    · by_cases hnoF : ∀ f : τ, T.mul f f = f → T.mul f w0 = w0 → NoRegT0Div T hPT w0 (T.mul f v)
      · -- BadV T hPT w0 v holds! Use INV_B!
        have hw0_mem : Phi_T T hPT w0 w0 (xRep T hPT w0, zBasis T hPT ⟨0, w0⟩) :=
          ⟨0, AddClose.of_mem (Or.inr ⟨hw0, rfl⟩)⟩
        obtain ⟨n, hn⟩ := (heq _).1 hw0_mem
        exact (hinv n).2 v ⟨hv_reg, hnotC, hno_v, hnoF, hpi⟩ hn
      · -- Some f ∈ F(w0) has ¬ NoRegT0Div (f * v) → Phi_T (f * v) has z = 0 → Phi_T v has z = 0!
        have hexF : ∃ f : τ, T.mul f f = f ∧ T.mul f w0 = w0 ∧ ¬ NoRegT0Div T hPT w0 (T.mul f v) := by
          apply Classical.byContradiction; intro hno
          apply hnoF; intro f hf hfw
          exact Classical.byContradiction (fun hn => hno ⟨f, hf, hfw, hn⟩)
        obtain ⟨f, hf, hfw, hnot_fv⟩ := hexF
        obtain ⟨gfv, hgfv, hgz0⟩ := hregT0_has_z0 (T.mul f v) hnot_fv
        obtain ⟨D, hD1, hDg⟩ := (GGroup T hPT).periodic gfv
        obtain ⟨gf, gv, hgf, hgv, hadd, _, _⟩ := Phi_T_split_bounded T hPT w0 hT1_reg f v gfv hgfv hD1 hDg
        have hfT1 : inT1Abs T hPT w0 f := by
          unfold inT1Abs; rw [T.idem_of_is_idem hPT hf]; exact hfw
        obtain ⟨nf, hnf⟩ := hgf
        have hgf_z0 : gf.2 = (ZGroup T hPT).zero := A_stage_inT1_z_zero T hPT w0 hT1_reg hfT1 hnf
        have hgv_z0 : gv.2 = (ZGroup T hPT).zero := by
          have h2 := congrArg Prod.snd hadd
          change (ZGroup T hPT).add gf.2 gv.2 = gfv.2 at h2
          rw [hgf_z0, (ZGroup T hPT).zero_add, hgz0] at h2
          exact h2
        exact hno_z0 gv hgv hgv_z0
    · obtain ⟨gv, hgv, hgz0⟩ := hregT0_has_z0 v hno_v
      exact hno_z0 gv hgv hgz0

/-! ## Section 5: Main Theorem — Complete Affirmative Resolution of Problem 5.3 -/

/-- Stronger Theorem 1: if `u ≠ v` and `π(u) = π(v)`, then one of `w ∈ {u, v}` is non-regular
    and satisfies `¬ Cset S w (other)`. -/
theorem theta_separates_Cset {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {u v : α}
    (hne : u ≠ v) (hpi : S.pi hP u = S.pi hP v) :
    (S.pi hP u ≠ u ∧ ¬ Cset S u v) ∨ (S.pi hP v ≠ v ∧ ¬ Cset S v u) := by
  have heq_idem : S.idem hP u = S.idem hP v := by
    rw [← S.idem_pi hP u, hpi, S.idem_pi hP v]
  by_cases hu : S.pi hP u = u
  · have hv : S.pi hP v ≠ v := by intro hv; apply hne; rw [← hu, hpi, hv]
    refine Or.inr ⟨hv, fun hC => ?_⟩
    rcases hC with heq | ⟨f, _, _, hfu⟩
    · exact hne heq
    · apply hv
      unfold CommSemigroup.pi
      rw [← heq_idem, ← hfu, S.mul_assoc, S.mul_comm u (S.idem hP u)]
      have : S.mul (S.idem hP u) u = u := by rw [S.mul_comm]; exact hu
      rw [this]
  · by_cases hCu : Cset S u v
    · rcases hCu with heq | ⟨f, _, _, hfv⟩
      · exact False.elim (hne heq.symm)
      · have hv : S.pi hP v ≠ v := by
          intro hv; apply hu
          unfold CommSemigroup.pi
          rw [heq_idem, ← hfv, S.mul_assoc, S.mul_comm v (S.idem hP v)]
          have : S.mul (S.idem hP v) v = v := by rw [S.mul_comm]; exact hv
          rw [this]
        refine Or.inr ⟨hv, fun hCv => ?_⟩
        rcases hCv with heq | ⟨g, _, hgv, hgu⟩
        · exact hne heq
        · apply hne
          calc u = S.mul f v := hfv.symm
            _ = S.mul f (S.mul g v) := by rw [hgv]
            _ = S.mul g (S.mul f v) := by rw [← S.mul_assoc, S.mul_comm f g, S.mul_assoc]
            _ = S.mul g u := by rw [hfv]
            _ = v := hgu
    · exact Or.inl ⟨hu, hCu⟩

theorem not_Cset_quot {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) {w v : α}
    (hnotC : ¬ Cset S w v) :
    ¬ Cset (QuotSemigroup S hP w) (qmk S hP w w) (qmk S hP w v) := by
  intro hCq
  apply hnotC
  rcases hCq with heq | ⟨f, hf, hfw, hfv⟩
  · exact (Quotient.exact heq.symm).mem_Cset
  · induction f using Quotient.ind with | _ a =>
    -- `qmk e(a) = f` because `f` is idempotent!
    have hq_ea : qmk S hP w (S.idem hP a) = qmk S hP w a := by
      have := QuotSemigroup.idem_mk S hP w a
      rw [(QuotSemigroup S hP w).idem_of_is_idem (QuotSemigroup.isPeriodic S hP w) hf] at this
      exact this.symm
    have hea_inS1 : inS1 S hP w a := (inT1_mk_iff S hP w a).1 (by
      unfold inT1; rw [QuotSemigroup.idem_mk, hq_ea]; exact hfw)
    have hth_v : Theta S hP w w (S.mul (S.idem hP a) v) := by
      have hq : qmk S hP w w = qmk S hP w (S.mul (S.idem hP a) v) := by
        rw [← QuotSemigroup.mul_qmk, hq_ea]; exact hfv.symm
      exact Quotient.exact hq
    rcases hth_v.mem_Cset with heq | ⟨g, hg, hgw, hgv⟩
    · exact Or.inr ⟨S.idem hP a, S.idem_idem hP a, hea_inS1, heq⟩
    · refine Or.inr ⟨S.mul g (S.idem hP a), ?_, ?_, ?_⟩
      · calc S.mul (S.mul g (S.idem hP a)) (S.mul g (S.idem hP a))
          _ = S.mul (S.mul g g) (S.mul (S.idem hP a) (S.idem hP a)) := by
            rw [S.mul_assoc, ← S.mul_assoc (S.idem hP a), S.mul_comm (S.idem hP a) g,
                S.mul_assoc g (S.idem hP a), ← S.mul_assoc]
          _ = S.mul g (S.idem hP a) := by rw [hg, S.idem_idem]
      · rw [S.mul_assoc, hea_inS1, hgw]
      · rw [S.mul_assoc]; exact hgv

/-- **Main Theorem (Complete Affirmative Resolution of Problem 5.3, Bershadsky & Kublanovsky):**
    Every periodic commutative semigroup `S` is embeddable into the power semigroup `P(G)`
    over a periodic Abelian group `G`. -/
theorem periodic_comm_semigroup_embeds_in_power_semigroup
    {α : Type u} (S : CommSemigroup α) (hP : S.IsPeriodic) :
    ∃ (G : Type u) (AG : PeriodicAbGroup G) (Φ : α → (G → Prop)),
      (∀ s : α, ∃ g : G, Φ s g) ∧
      (∀ a b : α, ∀ g : G,
        Φ (S.mul a b) g ↔ ∃ x y : G, Φ a x ∧ Φ b y ∧ AG.add x y = g) ∧
      (∀ a b : α, (∀ g : G, Φ a g ↔ Φ b g) → a = b) := by
  let NonReg := { w : α // S.pi hP w ≠ w }
  let Tw : ∀ w : NonReg, CommSemigroup (QuotS S hP w.1) := fun w => QuotSemigroup S hP w.1
  let hPTw : ∀ w : NonReg, (Tw w).IsPeriodic := fun w => QuotSemigroup.isPeriodic S hP w.1
  let Gw : NonReg → Type u := fun w => GSpace (Tw w) (hPTw w)
  let GGw : ∀ w : NonReg, PeriodicAbGroup (Gw w) := fun w => GGroup (Tw w) (hPTw w)
  let G : Type u := H0 S hP × TorProd Gw GGw
  let AG : PeriodicAbGroup G := ProdPeriodicAbGroup (H0Group S hP) (TorProdGroup Gw GGw)
  let Phiw : ∀ (w : NonReg), α → Gw w → Prop :=
    fun w s g => Phi_T (Tw w) (hPTw w) (qmk S hP w.1 w.1) (qmk S hP w.1 s) g
  let Φ : α → G → Prop :=
    fun s g => pi0 S hP s g.1 ∧ ∀ w : NonReg, Phiw w s (g.2.1 w)
  -- Helper: uniform bounded-order witness for `s : α` in `TorProd Gw GGw`
  have hex_tor : ∀ s : α, ∃ f : TorProd Gw GGw, ∀ w : NonReg, Phiw w s (f.1 w) := by
    intro s
    let f_raw : ∀ w : NonReg, Gw w := fun w =>
      Classical.choose (Phi_T_nonempty_bounded (Tw w) (hPTw w) (qmk S hP w.1 w.1) (qmk S hP w.1 s))
    have hf_spec : ∀ w : NonReg, Phiw w s (f_raw w) ∧
        (GGw w).nsmul ((Tw w).minOrdG (hPTw w) (qmk S hP w.1 s) *
          ((Tw w).minIdx (hPTw w) (qmk S hP w.1 s) + 2)) (f_raw w) = (GGw w).zero :=
      fun w => Classical.choose_spec (Phi_T_nonempty_bounded (Tw w) (hPTw w) (qmk S hP w.1 w.1) (qmk S hP w.1 s))
    let B := fact (S.minOrdG hP s) * fact (S.minIdx hP s + 2)
    have hB1 : 1 ≤ B := Nat.mul_pos (fact_pos _) (fact_pos _)
    have hBord : ∀ w : NonReg, (GGw w).nsmul B (f_raw w) = (GGw w).zero := by
      intro w
      have hd1 : (Tw w).minOrdG (hPTw w) (qmk S hP w.1 s) ∣ fact (S.minOrdG hP s) :=
        dvd_fact ((Tw w).minOrdG_pos (hPTw w) _) (QuotSemigroup.minOrdG_mk_le S hP w.1 s)
      have hd2 : (Tw w).minIdx (hPTw w) (qmk S hP w.1 s) + 2 ∣ fact (S.minIdx hP s + 2) :=
        dvd_fact (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _))
          (Nat.add_le_add_right (QuotSemigroup.minIdx_mk_le S hP w.1 s) 2)
      obtain ⟨q₁, hq₁⟩ := hd1
      obtain ⟨q₂, hq₂⟩ := hd2
      have hdvd : (Tw w).minOrdG (hPTw w) (qmk S hP w.1 s) * ((Tw w).minIdx (hPTw w) (qmk S hP w.1 s) + 2) ∣ B := by
        refine ⟨q₁ * q₂, ?_⟩
        simp only [B, hq₁, hq₂]
        rw [Nat.mul_assoc, ← Nat.mul_assoc q₁, Nat.mul_comm q₁ ((Tw w).minIdx (hPTw w) (qmk S hP w.1 s) + 2),
            Nat.mul_assoc _ q₁, ← Nat.mul_assoc]
      exact (GGw w).nsmul_dvd hdvd (hf_spec w).2
    exact ⟨⟨f_raw, ⟨B, hB1, hBord⟩⟩, fun w => (hf_spec w).1⟩
  refine ⟨G, AG, Φ, ?_, ?_, ?_⟩
  · -- 1. Nonempty
    intro s
    obtain ⟨f, hf⟩ := hex_tor s
    exact ⟨(xRep S hP s, f), pi0_xRep S hP s, hf⟩
  · -- 2. Homomorphism into P(G)
    intro a b g
    constructor
    · intro ⟨hpi_ab, hfw_ab⟩
      obtain ⟨h₁, h₂, hh₁, hh₂, hh_add⟩ := (pi0_mul S hP a b g.1).1 hpi_ab
      obtain ⟨D, hD1, hDg2⟩ := g.2.2
      -- For each w, use Phi_T_split_bounded with uniform bound M_unif!
      have hex_w : ∀ w : NonReg, ∃ x y : Gw w,
          Phiw w a x ∧ Phiw w b y ∧ (GGw w).add x y = g.2.1 w ∧
          (GGw w).nsmul (fact D * (Tw w).minOrdG (hPTw w) (qmk S hP w.1 a) *
            (Tw w).minOrdG (hPTw w) (qmk S hP w.1 b) *
            (max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2)) x = (GGw w).zero ∧
          (GGw w).nsmul (fact D * (Tw w).minOrdG (hPTw w) (qmk S hP w.1 a) *
            (Tw w).minOrdG (hPTw w) (qmk S hP w.1 b) *
            (max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2)) y = (GGw w).zero := by
        intro w
        exact Phi_T_split_bounded (Tw w) (hPTw w) (qmk S hP w.1 w.1)
          (fun t ht => inT1_regular S hP w.1 ht)
          (qmk S hP w.1 a) (qmk S hP w.1 b) (g.2.1 w) (hfw_ab w) hD1 (hDg2 w)
      let f₁_raw : ∀ w : NonReg, Gw w := fun w => Classical.choose (hex_w w)
      let f₂_raw : ∀ w : NonReg, Gw w := fun w => Classical.choose (Classical.choose_spec (hex_w w))
      have hf_sp : ∀ w : NonReg,
          Phiw w a (f₁_raw w) ∧ Phiw w b (f₂_raw w) ∧ (GGw w).add (f₁_raw w) (f₂_raw w) = g.2.1 w ∧
          (GGw w).nsmul (fact D * (Tw w).minOrdG (hPTw w) (qmk S hP w.1 a) *
            (Tw w).minOrdG (hPTw w) (qmk S hP w.1 b) *
            (max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2)) (f₁_raw w) = (GGw w).zero ∧
          (GGw w).nsmul (fact D * (Tw w).minOrdG (hPTw w) (qmk S hP w.1 a) *
            (Tw w).minOrdG (hPTw w) (qmk S hP w.1 b) *
            (max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2)) (f₂_raw w) = (GGw w).zero :=
        fun w => Classical.choose_spec (Classical.choose_spec (hex_w w))
      let M_unif := fact D * fact (S.minOrdG hP a) * fact (S.minOrdG hP b) *
        fact (max (S.minIdx hP a) (S.minIdx hP b) + 2)
      have hM1 : 1 ≤ M_unif :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
      have hdvd_unif : ∀ w : NonReg,
          fact D * (Tw w).minOrdG (hPTw w) (qmk S hP w.1 a) *
            (Tw w).minOrdG (hPTw w) (qmk S hP w.1 b) *
            (max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2) ∣ M_unif := by
        intro w
        obtain ⟨q₁, hq₁⟩ := dvd_fact ((Tw w).minOrdG_pos (hPTw w) _) (QuotSemigroup.minOrdG_mk_le S hP w.1 a)
        obtain ⟨q₂, hq₂⟩ := dvd_fact ((Tw w).minOrdG_pos (hPTw w) _) (QuotSemigroup.minOrdG_mk_le S hP w.1 b)
        have hmax_le : max ((Tw w).minIdx (hPTw w) (qmk S hP w.1 a)) ((Tw w).minIdx (hPTw w) (qmk S hP w.1 b)) + 2
            ≤ max (S.minIdx hP a) (S.minIdx hP b) + 2 := by
          have ha_le : (Tw w).minIdx (hPTw w) (qmk S hP w.1 a) ≤ S.minIdx hP a :=
            QuotSemigroup.minIdx_mk_le S hP w.1 a
          have hb_le : (Tw w).minIdx (hPTw w) (qmk S hP w.1 b) ≤ S.minIdx hP b :=
            QuotSemigroup.minIdx_mk_le S hP w.1 b
          have h1 := Nat.le_max_left (S.minIdx hP a) (S.minIdx hP b)
          have h2 := Nat.le_max_right (S.minIdx hP a) (S.minIdx hP b)
          omega
        obtain ⟨q₃, hq₃⟩ := dvd_fact (Nat.le_trans (Nat.le_succ 1) (Nat.le_add_left 2 _)) hmax_le
        refine ⟨q₁ * q₂ * q₃, ?_⟩
        simp only [M_unif, hq₁, hq₂, hq₃]
        -- Pure Nat associativity & commutativity!
        have hmul4 : ∀ x y₁ y₂ y₃ r₁ r₂ r₃ : Nat,
            x * (y₁ * r₁) * (y₂ * r₂) * (y₃ * r₃) = x * y₁ * y₂ * y₃ * (r₁ * r₂ * r₃) := by
          intro x y₁ y₂ y₃ r₁ r₂ r₃
          calc x * (y₁ * r₁) * (y₂ * r₂) * (y₃ * r₃)
            _ = x * y₁ * r₁ * y₂ * r₂ * y₃ * r₃ := by simp only [Nat.mul_assoc]
            _ = x * y₁ * y₂ * r₁ * r₂ * y₃ * r₃ := by rw [Nat.mul_right_comm (x * y₁) r₁ y₂]
            _ = x * y₁ * y₂ * (r₁ * r₂) * y₃ * r₃ := by rw [Nat.mul_assoc (x * y₁ * y₂) r₁ r₂]
            _ = x * y₁ * y₂ * y₃ * (r₁ * r₂) * r₃ := by rw [Nat.mul_right_comm (x * y₁ * y₂) (r₁ * r₂) y₃]
            _ = x * y₁ * y₂ * y₃ * (r₁ * r₂ * r₃) := by rw [Nat.mul_assoc (x * y₁ * y₂ * y₃)]
        exact hmul4 _ _ _ _ _ _ _
      let f₁ : TorProd Gw GGw := ⟨f₁_raw, ⟨M_unif, hM1, fun w => (GGw w).nsmul_dvd (hdvd_unif w) (hf_sp w).2.2.2.1⟩⟩
      let f₂ : TorProd Gw GGw := ⟨f₂_raw, ⟨M_unif, hM1, fun w => (GGw w).nsmul_dvd (hdvd_unif w) (hf_sp w).2.2.2.2⟩⟩
      refine ⟨(h₁, f₁), (h₂, f₂), ⟨hh₁, fun w => (hf_sp w).1⟩, ⟨hh₂, fun w => (hf_sp w).2.1⟩, ?_⟩
      exact Prod.ext hh_add (Subtype.ext (funext fun w => (hf_sp w).2.2.1))
    · rintro ⟨x, y, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩, rfl⟩
      exact ⟨(pi0_mul S hP a b _).2 ⟨x.1, y.1, hx1, hy1, rfl⟩,
        fun w => Phi_T_add (Tw w) (hPTw w) (qmk S hP w.1 w.1) (hx2 w) (hy2 w)⟩
  · -- 3. Injectivity
    intro u v huv
    -- First show π(u) = π(v) via pi0_inj_pi
    have hpi_iff : ∀ h : H0 S hP, pi0 S hP u h ↔ pi0 S hP v h := by
      intro h
      constructor
      · intro hu
        obtain ⟨fu, hfu⟩ := hex_tor u
        exact ((huv (h, fu)).1 ⟨hu, hfu⟩).1
      · intro hv
        obtain ⟨fv, hfv⟩ := hex_tor v
        exact ((huv (h, fv)).2 ⟨hv, hfv⟩).1
    have hpi : S.pi hP u = S.pi hP v := pi0_inj_pi S hP hpi_iff
    apply Classical.byContradiction
    intro hne
    -- Helper: if w ∈ NonReg and ¬ Cset S w t and π(w) = π(t), contradict Φ w ↔ Φ t!
    have hcontra : ∀ w t : α, (hw : S.pi hP w ≠ w) → ¬ Cset S w t → S.pi hP t = S.pi hP w →
        (∀ g : G, Φ w g ↔ Φ t g) → False := by
      intro w t hw hnotC hpi_tw hwt
      let wsub : NonReg := ⟨w, hw⟩
      have hsep := Phi_T_sep (Tw wsub) (hPTw wsub)
        (by
          intro hreg
          have : inT1 S hP w (qmk S hP w w) := by
            unfold inT1
            have : (Tw wsub).pi (hPTw wsub) (qmk S hP w w) = qmk S hP w w := hreg
            unfold CommSemigroup.pi at this
            rw [(Tw wsub).mul_comm]; exact this
          exact w0_not_inT1 S hP hw this)
        (fun x hx => inT1_regular S hP w hx)
        (not_Cset_quot S hP hnotC)
        (by rw [QuotSemigroup.pi_mk, QuotSemigroup.pi_mk, hpi_tw])
      apply hsep
      intro gw
      haveI := Classical.propDecidable
      constructor
      · intro hgw
        obtain ⟨fw, hfw⟩ := hex_tor w
        obtain ⟨Dw, hDw1, hDgw⟩ := (GGw wsub).periodic gw
        obtain ⟨Df, hDf1, hDfw⟩ := fw.2
        let f' : TorProd Gw GGw :=
          ⟨fun w' => if h : w' = wsub then h ▸ gw else fw.1 w',
           ⟨Dw * Df, Nat.mul_pos hDw1 hDf1, fun w' => by
             dsimp only; split
             · next h => subst h; exact (GGw wsub).nsmul_dvd ⟨Df, rfl⟩ hDgw
             · exact (GGw w').nsmul_dvd ⟨Dw, Nat.mul_comm Dw Df⟩ (hDfw w')⟩⟩
        have hmem_w : Φ w (xRep S hP w, f') := by
          refine ⟨pi0_xRep S hP w, fun w' => ?_⟩
          dsimp only [f']
          split
          · next h => subst h; exact hgw
          · exact hfw w'
        have hmem_t := (hwt (xRep S hP w, f')).1 hmem_w
        have hgt := hmem_t.2 wsub
        dsimp only [f'] at hgt
        simp only [↓reduceDIte] at hgt
        exact hgt
      · intro hgt
        obtain ⟨ft, hft⟩ := hex_tor t
        obtain ⟨Dt, hDt1, hDgt⟩ := (GGw wsub).periodic gw
        obtain ⟨Df, hDf1, hDft⟩ := ft.2
        let f' : TorProd Gw GGw :=
          ⟨fun w' => if h : w' = wsub then h ▸ gw else ft.1 w',
           ⟨Dt * Df, Nat.mul_pos hDt1 hDf1, fun w' => by
             dsimp only; split
             · next h => subst h; exact (GGw wsub).nsmul_dvd ⟨Df, rfl⟩ hDgt
             · exact (GGw w').nsmul_dvd ⟨Dt, Nat.mul_comm Dt Df⟩ (hDft w')⟩⟩
        have hmem_t : Φ t (xRep S hP t, f') := by
          refine ⟨pi0_xRep S hP t, fun w' => ?_⟩
          dsimp only [f']
          split
          · next h => subst h; exact hgt
          · exact hft w'
        have hmem_w := (hwt (xRep S hP t, f')).2 hmem_t
        have hgw := hmem_w.2 wsub
        dsimp only [f'] at hgw
        simp only [↓reduceDIte] at hgw
        exact hgw
    rcases theta_separates_Cset S hP hne hpi with ⟨hu, hnotCu⟩ | ⟨hv, hnotCv⟩
    · exact hcontra u v hu hnotCu hpi.symm huv
    · exact hcontra v u hv hnotCv hpi (fun g => (huv g).symm)

end LyapinProblem53

#print axioms LyapinProblem53.periodic_comm_semigroup_embeds_in_power_semigroup
