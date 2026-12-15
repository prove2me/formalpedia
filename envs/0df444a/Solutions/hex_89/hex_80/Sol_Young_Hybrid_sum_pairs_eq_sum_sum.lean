-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_eq_sum_sum
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T18:42:35.068984+00:00
-- url     : https://prove2.me/submissions/154d7600-69e3-41ff-9322-b4b9561a958b

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Mathlib

/-!
# Young's trivial bound (1.5)

`Δ(Q, k, T, N) ≤ 6200 (1 + log N)(1 + log T)(Q²kT√N + N)` (`trivial_bound`).

Split the pairs `(a, b)` according to `b ≤ √N` or `b > √N` (then `a < √N`). In the first part,
`∑_{a,b} α_{a,b} λ(a, b) = ∑_{b ≤ √N} \bar{ψ(b)} b^{−it} ∑_{a ≤ N/b} α_{a,b} ψ(a) a^{it}`; Cauchy–Schwarz
with weights `1/b`, `b` and the hybrid large sieve (`hybridLargeSieve`) for each inner sum, of
length `N/b`, give `(∑_{b ≤ √N} 1/b) ∑_b b (Q²kT + N/b) ∑_a |α_{a,b}|²`. The second part is the same
with `a` and `b` exchanged (and `α` conjugated).
-/

open Finset MeasureTheory

namespace Young.Hybrid

variable {Q k : ℕ}













/-! ### The pointwise split -/





















/-! ### The trivial bound -/













end Young.Hybrid



open Finset MeasureTheory
open Young
open Young.Hybrid
variable {Q k : ℕ}

/-- Reorganising a sum over pairs `(a, b)` with `b ≤ B` and `a ≤ L(b)`. -/
theorem solution {β : Type*} [AddCommMonoid β] (P : Finset (ℕ × ℕ)) (B : ℕ)
    (L : ℕ → ℕ) (hP : ∀ p ∈ P, (1 ≤ p.1 ∧ p.1 ≤ L p.2) ∧ (1 ≤ p.2 ∧ p.2 ≤ B))
    (f : ℕ × ℕ → β) :
    ∑ p ∈ P, f p = ∑ b ∈ Icc 1 B, ∑ a ∈ Icc 1 (L b), if (a, b) ∈ P then f (a, b) else 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := Icc 1 B)
    (fun p hp ↦ mem_Icc.2 (hP p hp).2)]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← sum_filter]
  refine sum_nbij' (fun p ↦ p.1) (fun a ↦ (a, b)) (fun p hp ↦ ?_) (fun a ha ↦ ?_)
    (fun p hp ↦ ?_) (fun a _ ↦ rfl) (fun p hp ↦ ?_)
  · rw [mem_filter] at hp ⊢
    obtain ⟨hpP, hpb⟩ := hp
    refine ⟨mem_Icc.2 ⟨(hP p hpP).1.1, hpb ▸ (hP p hpP).1.2⟩, ?_⟩
    rw [← hpb]; exact hpP
  · rw [mem_filter] at ha ⊢
    exact ⟨ha.2, rfl⟩
  · rw [mem_filter] at hp
    simp only [← hp.2]
  · rw [mem_filter] at hp
    simp only [← hp.2]
