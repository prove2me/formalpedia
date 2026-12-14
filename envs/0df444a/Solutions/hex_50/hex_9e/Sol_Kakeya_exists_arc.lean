-- Prove2me | solution 1 for Kakeya.exists_arc
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:50:08.115756+00:00
-- url     : https://prove2.me/submissions/442ebee2-d581-4a4d-bc18-88cf3ae0e35d

/-
Kakeya/Cover.lean

The multi-scale covering argument (the Córdoba route to the planar Kakeya theorem).

The main results of this file are

* `volume_biUnion_closedBall_image_le` and `volume_cthickening_image_le` — a subset of a segment of
  `1`-dimensional length `λ` has an `r`-neighbourhood of area at least `2 r λ`; this converts the
  one-dimensional covering of a Kakeya segment into a lower bound for the area of its intersection
  with a tube;
* `cover_setup` — the scale decomposition of an arbitrary small-diameter countable cover, the
  disjoint refinement into threshold layers `Hs k`, and the one-dimensional coverage inequality
  `3/4 ≤ ∑ k, lam k θ`;
* `cover_sum_bound_core` — the multi-scale counting bound, assembling the discrete operator bound
  of `Kakeya.Operator` with the direction-circle pigeonhole;
* `cover_sum_bound` — the resulting statement consumed by `Kakeya.Hausdorff`: for every `d < 2`
  there is `c ≠ 0` with `∑ₙ (ediam (t n)) ^ d ≥ c` for *every* countable cover `t` of a Kakeya set
  by sets of diameter at most `1/16`.

The final assembly into `dimH E = 2` is in `Kakeya.Main`.
-/

import Mathlib

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/


lemma solution (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
    ∃ i : Fin N, s ∈ Set.Ico ((i:ℝ)/N) (((i:ℝ)+1)/N) := by
  have hN' : (0:ℝ) < (N:ℝ) := by exact_mod_cast hN
  have hsN : s * (N:ℝ) ∈ Set.Ico (0:ℝ) (N:ℝ) := by
    rw [Set.mem_Ico] at hs ⊢
    exact ⟨mul_nonneg hs.1 (le_of_lt hN'), by nlinarith [hs.2]⟩
  have hlt : ⌊s * (N:ℝ)⌋₊ < N := by
    rw [Nat.floor_lt hsN.1]; exact hsN.2
  refine ⟨⟨⌊s * (N:ℝ)⌋₊, hlt⟩, ?_⟩
  rw [Set.mem_Ico]
  constructor
  · rw [div_le_iff₀ hN']
    simpa only [Fin.val_mk] using Nat.floor_le hsN.1
  · rw [lt_div_iff₀ hN']
    have := Nat.lt_floor_add_one (s * (N:ℝ))
    linarith
