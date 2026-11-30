-- Prove2me | solution 1 for O3.Stage3Anchor.firstOrderConvex_of_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:27:11.227962+00:00
-- url     : https://prove2.me/submissions/6722dc19-7c13-4040-816b-8834073bc4bd

import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Mathlib.Analysis.Convex.Deriv
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Theorems.hex_ea.hex_58.Thm_O3_Stage3Anchor_hasDerivAt_objectiveLine
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {d : ℕ} {f : Vec d → ℝ}
    {grad : Vec d → Vec d} (hconv : IsConvexObjective f)
    (hgrad : IsCoordinateGradient f grad) : FirstOrderConvex f grad := by
  intro x y
  have hlineConv : ConvexOn ℝ Set.univ (objectiveLine f x y) := by
    have hc := hconv.comp_affineMap (AffineMap.lineMap x y)
    change ConvexOn ℝ Set.univ (f ∘ AffineMap.lineMap x y)
    simpa only [Set.preimage_univ] using hc
  have htangent := hlineConv.le_slope_of_hasDerivAt
    (x := (0 : ℝ)) (y := (1 : ℝ)) (by simp) (by simp) (by norm_num)
    (hasDerivAt_objectiveLine hgrad x y 0)
  norm_num [slope, objectiveLine, AffineMap.lineMap_apply_zero,
    AffineMap.lineMap_apply_one] at htangent
  linarith
end O3.Stage3Anchor
