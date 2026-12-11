# Affirmative Resolution of Lyapin's Notebook Problem 5.3 (`MATH-10008`): Every Periodic Commutative Semigroup Embeds in the Power Semigroup of a Periodic Abelian Group

[![unsolved-science PR #4901](https://img.shields.io/badge/unsolved--science-PR%20%234901-blue)](https://github.com/Okidoki9903/unsolved-science/pull/4901)
[![Verify Lean 4](https://github.com/sntntHb/periodic-comm-power-semigroup-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/periodic-comm-power-semigroup-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25075919.svg)](https://doi.org/10.5281/zenodo.25075919)

This repository contains a complete, machine-verified affirmative resolution of **Problem 5.3** (S. G. Bershadsky & S. I. Kublanovsky) from:

> *The Lyapin's Notebook: Unsolved Problems in the Theory of Semigroups* (`arXiv:2604.04763`, April 2026, Section 5; continuation of *The Sverdlovsk Notebook*).

**Scope & Disjointness:** Strictly disjoint from PR `#4897` (Sverdlovsk Notebook Problem T37, Al. A. Markov).

---

## Verbatim Problem Statement

> **Problem 5.3 (S. G. Bershadsky, S. I. Kublanovsky).** *Is every periodic commutative semigroup embeddable into the power semigroup over a periodic Abelian group?*

## Main Result

**Answer: Yes** — for **every** periodic commutative semigroup $S$ (finite or infinite, of arbitrary cardinality `α : Type u`), there exists a periodic Abelian group $G$ and an injective homomorphism $\Phi : S \hookrightarrow \mathcal{P}(G)$ into the power semigroup of nonempty subsets of $G$ (`LyapinProblem53.periodic_comm_semigroup_embeds_in_power_semigroup`).

### Proof Architecture
1. **Clifford Base Embedding ($H\sb 0(S)$):** Decompose $S$ via unique idempotent power $e(s)$, minimal index $\mathrm{minIdx}(s)$, Clifford projection $\pi(s) = s \cdot e(s) \in G\sb {e(s)}$, and minimal group order $\mathrm{minOrdG}(s)$, constructing $H\sb 0(S) = \mathrm{Tor}(\prod\sb {d \in E(S)} (G\sb d \times \mathbb{Z}/2\mathbb{Z}))$ and $\pi\sb 0 : S \to \mathcal{P}(H\sb 0(S))$ separating all $\pi$-classes.
2. **Exact Prime-Filter Congruence $\Theta(w)$:** For each non-regular $w \in S$, the prime filter $F(w) = \{f \in E(S) \mid f w = w\}$ induces the smallest congruence $\Theta(w)$ identifying $(s, \pi(s))$ for $e(s) \in F(w)$, separating $u \neq v$ with $\pi(u) = \pi(v)$ while preserving $\mathrm{minOrdG}$ and $\mathrm{minIdx}$ monotonically.
3. **$\mathbb{N}$-Stage Fresh-Coordinate Construction ($\Phi\sb T$):** On $T = S / \Theta(w)$, construct $G\sb w = H\sb 0(T) \times \mathrm{ZSpace}(T)$ via an $\omega$-stage additive closure maintaining invariants `INV_A` and `INV_B`, separating $w\sb 0$ from all $v \notin \mathrm{Cset}(T, w\sb 0)$ with explicit factorial-bounded-order splitting.
4. **Global Torsion-Product Assembly:** Combine $\pi\sb 0$ and $\{\Phi\sb {T\sb w}\}\sb {w \in S \setminus R(S)}$ inside $G = H\sb 0(S) \times \mathrm{TorProd}(G\sb w)$ using uniform factorial order bounds to obtain the injective homomorphism $\Phi : S \hookrightarrow \mathcal{P}(G)$.

---

## Files

| File | Description |
| --- | --- |
| [`Problem53.lean`](Problem53.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 3,576 lines) proving `LyapinProblem53.periodic_comm_semigroup_embeds_in_power_semigroup` in arbitrary universe `u`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier testing all structural theorems, `H0` embeddings, and `INV_A`/`INV_B` invariants across 5 benchmark non-regular semigroups and all 39 non-isomorphic order-4 commutative semigroups with zero. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, December 2026 literature audit, complete proof architecture, and verification summary. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Problem53.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms LyapinProblem53.periodic_comm_semigroup_embeds_in_power_semigroup` reports exclusively `[propext, Classical.choice, Quot.sound]`.
