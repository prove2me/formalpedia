-- Prove2me | solution 1 for GlobalTheory.CompBounds.sq_add_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:06:08.867859+00:00
-- url     : https://prove2.me/submissions/623052cf-4b30-48ba-ab1d-691badb1410b

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_42.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothBoundedGradientOnHalfBallStatement
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqGradientIdentityStatement
import Definitions.hex_98.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscBoundaryDistanceEstimate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.CompBounds
namespace GlobalTheory.CompBounds
theorem _root_.solution (x y δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1 / 2) :
    δ * x ^ 2 - 2 * δ * y ^ 2 ≤ (x + y) ^ 2 := by
  have h1' : 0 < 1 - δ := by linarith
  have key : 0 ≤ (1 - δ) * ((x + y) ^ 2 - (δ * x ^ 2 - 2 * δ * y ^ 2)) := by
    nlinarith [sq_nonneg ((1 - δ) * x + y), mul_nonneg h0.le (by linarith : (0:ℝ) ≤ 1 - 2 * δ), sq_nonneg y]
  have := (mul_nonneg_iff_of_pos_left h1').1 key
  linarith
end GlobalTheory.CompBounds
