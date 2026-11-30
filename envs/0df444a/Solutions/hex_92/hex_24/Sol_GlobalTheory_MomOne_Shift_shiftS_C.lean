-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.shiftS_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:28.364961+00:00
-- url     : https://prove2.me/submissions/c077b54c-4d41-405a-8ee0-36aa2e158914

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_18.hex_af.Thm_GlobalTheory_MomOne_Shift_coeff_shiftS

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
theorem _root_.solution (ζ c : ℂ_[q]) : shiftS ζ (C c) = C c := by
  ext n
  rw [coeff_shiftS, tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  by_cases hn : n = 0 <;> simp [PowerSeries.coeff_C, PowerSeries.coeff_one, hn]
end GlobalTheory.MomOne.Shift
