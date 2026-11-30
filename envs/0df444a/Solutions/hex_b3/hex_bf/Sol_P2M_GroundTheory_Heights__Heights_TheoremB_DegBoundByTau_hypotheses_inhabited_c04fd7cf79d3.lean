-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_DegBoundByTau_hypotheses_inhabited_c04fd7cf79d3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:41.208089+00:00
-- url     : https://prove2.me/submissions/06d3a92b-bf19-4ac3-b3a3-192d2fc4bf74

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume
import Theorems.hex_f9.hex_42.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_degForm_of_two_variables_388732fad447

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)
attribute [instance] VolumeSystem.compFintype VolumeSystem.clGroup VolumeSystem.clModule
namespace GroundTheory.Heights₂.Heights.TheoremB
namespace DegBoundByTau
theorem _root_.solution :
    DegForm d1 1 ∧ (0 : ℝ) ≤ 1 ∧ (0 : ℝ) ≤ 1 / 4 ∧ ‖(1 / 2 : ℝ) • halfWeight‖ ≤ 1 ∧
      gap d1 0 ((1 / 2 : ℝ) • halfWeight) = 2 * (1 / 4) := by
  have hne : p1 ≠ p0 := by decide
  refine ⟨degForm_of_two_variables, zero_le_one, by norm_num, ?_, ?_⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun p => ?_)
    simp only [Pi.smul_apply, smul_eq_mul, halfWeight]
    split_ifs <;> norm_num
  · rw [gap_eq_sub_of_two_variables]; simp [halfWeight, hne]; norm_num
end DegBoundByTau
end GroundTheory.Heights₂.Heights.TheoremB
