-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_normSq_pow_mul_rpow_neg_7c0bf53c6cc0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:43.442993+00:00
-- url     : https://prove2.me/submissions/9044916f-9350-4df4-8f23-352b55a8776f

import Mathlib
import Definitions.hex_2c.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionNearS
import Definitions.hex_bb.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOne
import Definitions.hex_eb.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_DivisionDimOneQuot
import Definitions.hex_ea.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDivisionDimOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (a b : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ‖a ^ n * b‖ ^ 2 * (‖a‖ ^ 2) ^ (-(n : ℝ)) = ‖b‖ ^ 2 := by
  have hpos : 0 < ‖a‖ ^ 2 := by positivity
  rw [Real.rpow_neg hpos.le, Real.rpow_natCast, norm_mul, norm_pow]
  have : (‖a‖ ^ 2) ^ n ≠ 0 := by positivity
  field_simp
  ring
end GroundTheory.Heights₂.Heights.EffectiveHS
