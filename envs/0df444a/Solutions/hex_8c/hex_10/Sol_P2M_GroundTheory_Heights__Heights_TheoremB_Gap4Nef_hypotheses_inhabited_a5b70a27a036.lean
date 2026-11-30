-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_Gap4Nef_hypotheses_inhabited_a5b70a27a036
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:54.899127+00:00
-- url     : https://prove2.me/submissions/99125249-e801-43df-8066-f8032ee4d487

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c4.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_FlagIntegralRealEqMulDdConst
import Definitions.hex_d8.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsVolume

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
namespace Gap4Nef
theorem _root_.solution :
    (0 : ℝ) < 1 ∧ (10 : ℝ) ≤ 10 ∧ 2 + 8 * (d1.f : ℝ) / 1 ≤ 10 ∧
      5 * (d1.f : ℝ) / 10 ≤ gap d1 0 halfWeight ∧
      (∀ τ, τ ≠ 0 → (1 : ℝ) / 2 ≤ gap d1 τ halfWeight) ∧ ‖halfWeight‖ ≤ 1 := by
  have hne : p1 ≠ p0 := by decide
  refine ⟨one_pos, le_rfl, by norm_num, ?_, fun τ hτ => absurd (Subsingleton.elim τ 0) hτ, ?_⟩
  · rw [gap_eq_sub_of_two_variables]; simp [halfWeight, hne]; norm_num
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun p => ?_)
    unfold halfWeight
    split_ifs <;> norm_num
end Gap4Nef
end GroundTheory.Heights₂.Heights.TheoremB
