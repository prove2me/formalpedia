-- Prove2me | solution 1 for GlobalTheory.CompBounds.xt_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:18:11.16236+00:00
-- url     : https://prove2.me/submissions/68554f7e-a16f-4f17-824a-0a53c8f76a68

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
theorem _root_.solution {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < x * (-Real.log x / (2 * Real.pi)) ∧ x * (-Real.log x / (2 * Real.pi)) ≤ 1 := by
  have hl : Real.log x < 0 := Real.log_neg h0 h1
  have h2 := Real.one_sub_inv_le_log_of_pos h0
  have hπ := Real.pi_gt_three
  constructor
  · apply mul_pos h0; apply div_pos (by linarith); positivity
  · have : x * (-Real.log x) ≤ 1 := by
      have : x * x⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
      nlinarith
    rw [mul_div_assoc']
    rw [div_le_one (by positivity)]
    nlinarith
end GlobalTheory.CompBounds
