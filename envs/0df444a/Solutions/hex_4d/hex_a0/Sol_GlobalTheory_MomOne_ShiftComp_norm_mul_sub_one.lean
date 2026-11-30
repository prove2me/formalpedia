-- Prove2me | solution 1 for GlobalTheory.MomOne.ShiftComp.norm_mul_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:34:10.335349+00:00
-- url     : https://prove2.me/submissions/e6bfe4b1-173d-46ab-868c-f7c1bc8f62a5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_3a.hex_04.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesCoeffNormBoundedRingLaws
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_a0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpSeriesMultiplicativeShiftCompAndSubst
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_MomOne_ShiftComp_norm_le_one_of
import Theorems.hex_4f.hex_fa.Thm_GlobalTheory_MomOne_Shift_norm_le_one_of
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ShiftComp
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ShiftComp
theorem _root_.solution {ζ ξ : ℂ_[q]} (hζ : ‖ζ - 1‖ < 1) (hξ : ‖ξ - 1‖ < 1) : ‖ζ * ξ - 1‖ < 1 := by
  have e : ζ * ξ - 1 = ζ * (ξ - 1) + (ζ - 1) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hζ)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of hζ)).trans_lt hξ
end GlobalTheory.MomOne.ShiftComp
