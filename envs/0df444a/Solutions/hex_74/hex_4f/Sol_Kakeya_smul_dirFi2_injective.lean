-- Prove2me | solution 1 for Kakeya.smul_dirFi2_injective
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:54:31.574855+00:00
-- url     : https://prove2.me/submissions/d5179872-9000-4e4f-9f10-353ecd759fff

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
import Definitions.hex_d1.hex_e5.Def_Kakeya_Hausdorff_Defs

open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

namespace Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



end Kakeya


open scoped MeasureTheory ENNReal NNReal Topology BigOperators
open MeasureTheory Set Topology Metric Finset

open Kakeya

/-! ### Elementary sup-norm computations in `Fin 2 → ℝ` -/



lemma solution (θ : ℝ) : Function.Injective (fun x : ℝ => x • dirFi2 θ) := by
  intro x y hxy
  have h : (x - y) • dirFi2 θ = 0 := by
    have h2 : x • dirFi2 θ - y • dirFi2 θ = 0 := sub_eq_zero.mpr hxy
    rwa [← sub_smul] at h2
  have hcos := Real.cos_sq_add_sin_sq θ
  rcases eq_or_ne (Real.cos θ) 0 with hc | hc
  · have hs : Real.sin θ ≠ 0 := by
      intro hs; rw [hs, hc] at hcos; norm_num at hcos
    have := congrFun h 1
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, dirFi2, Matrix.cons_val_one] at this
    exact sub_eq_zero.mp (mul_eq_zero.mp this |>.resolve_right hs)
  · have := congrFun h 0
    simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, dirFi2, Matrix.cons_val_zero] at this
    exact sub_eq_zero.mp (mul_eq_zero.mp this |>.resolve_right hc)
