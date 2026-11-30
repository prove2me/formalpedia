-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.norm_le_one_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:30.215874+00:00
-- url     : https://prove2.me/submissions/25b7b40b-77fb-4088-a230-88193fa362f9

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution {ζ : ℂ_[q]} (h : ‖ζ - 1‖ < 1) : ‖ζ‖ ≤ 1 := by
  calc ‖ζ‖ = ‖(ζ - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖ζ - 1‖ ‖(1 : ℂ_[q])‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le h.le (by rw [norm_one])
end GlobalTheory.MomOne.Shift
