-- Prove2me | solution 1 for KarimiPL.Rel.rsi_of_qg_convex
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:20:51.914298+00:00
-- url     : https://prove2.me/submissions/123a31fd-24ff-4006-b106-ef601721cdb1

import Mathlib
import Definitions.hex_e2.hex_77.Def_ShiOptrates_FunctionClass
import Definitions.hex_95.hex_4b.Def_KarimiPL_Rel_Conditions

open KarimiPL.Rel

theorem solution {d : ℕ} (f : E d → ℝ) (hdiff : Differentiable ℝ f)
    (hconv : ConvexOn ℝ Set.univ f)
    (xstar : E d) (hxstar : ∀ y, f xstar ≤ f y)
    (p : E d → E d) (hp : IsProjSel f p)
    (μ : ℝ) (hμ : 0 < μ) (hQG : QG f p (f xstar) μ) :
    RSI f p (μ / 2) := by
  intro x
  have hvalue : f (p x) = f xstar :=
    le_antisymm ((hp x).1 xstar) (hxstar (p x))
  have hc : ConvexOn ℝ Set.univ
      (fun t : ℝ => f (AffineMap.lineMap x (p x) t)) := by
    simpa only [Set.preimage_univ, Function.comp_def] using
      hconv.comp_affineMap (AffineMap.lineMap x (p x))
  have hd : HasDerivAt (fun t : ℝ => f (AffineMap.lineMap x (p x) t))
      (inner ℝ (gradient f x) (p x - x)) 0 := by
    have hh := (hdiff (AffineMap.lineMap x (p x) (0 : ℝ))).hasFDerivAt.comp_hasDerivAt 0
      (AffineMap.hasDerivAt_lineMap :
        HasDerivAt (AffineMap.lineMap x (p x)) (p x - x) (0 : ℝ))
    simpa only [Function.comp_def, AffineMap.lineMap_apply_zero, inner_gradient_left] using hh
  have hs : inner ℝ (gradient f x) (p x - x) ≤ f (p x) - f x := by
    have hh := hc.le_slope_of_hasDerivAt (x := (0 : ℝ)) (y := 1)
      (Set.mem_univ _) (Set.mem_univ _) zero_lt_one hd
    simpa [slope] using hh
  rw [hvalue, inner_sub_right] at hs
  have hq := hQG x
  rw [inner_sub_right]
  linarith
