-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.shiftS_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:01:31.268392+00:00
-- url     : https://prove2.me/submissions/44b863e0-1787-41c7-9e8e-1e14b2891f77

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_MomOne_Shift_coeff_sS_pow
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
theorem _root_.solution (f : ℂ_[q]⟦X⟧) : shiftS 1 f = f := by
  ext n
  rw [coeff_shiftS, tsum_eq_single n (fun m hm => ?_)]
  · simp [coeff_sS_pow]
  · rw [coeff_sS_pow]
    rcases lt_or_gt_of_ne hm with hlt | hlt
    · simp [Nat.choose_eq_zero_of_lt hlt]
    · simp [Nat.sub_ne_zero_of_lt hlt]
end GlobalTheory.MomOne.Shift
