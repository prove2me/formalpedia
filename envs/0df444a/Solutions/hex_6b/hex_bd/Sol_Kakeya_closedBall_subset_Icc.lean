-- Prove2me | solution 1 for Kakeya.closedBall_subset_Icc
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:48:28.348204+00:00
-- url     : https://prove2.me/submissions/65babd6d-f808-4107-8027-699f532aef7b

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


lemma solution {a c : Fin 2 → ℝ} {ρ h : ℝ} (hh : 0 < h)
    (ha : ∀ i, |a i - c i| ≤ ρ) (y : Fin 2 → ℝ) (hy : dist y a ≤ h / 4) :
    y ∈ Set.Icc (c - (ρ + h) • 1) (c + (ρ + h) • 1) := by
  rw [Set.mem_Icc]
  have key : ∀ i, |y i - a i| ≤ h / 4 := by
    intro i
    have h2 : |(y - a) i| ≤ ‖y - a‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (y - a) i
    have h3 : ‖y - a‖ ≤ h / 4 := by rw [← dist_eq_norm]; exact hy
    simpa [Pi.sub_apply] using h2.trans h3
  constructor <;> intro i <;>
    simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  · linarith [abs_le.mp (key i), abs_le.mp (ha i), hh]
  · linarith [abs_le.mp (key i), abs_le.mp (ha i), hh]
