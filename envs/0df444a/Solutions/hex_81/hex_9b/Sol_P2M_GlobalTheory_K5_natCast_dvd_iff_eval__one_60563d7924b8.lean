-- Prove2me | solution 1 for P2M_GlobalTheory_K5_natCast_dvd_iff_eval__one_60563d7924b8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:15:23.248679+00:00
-- url     : https://prove2.me/submissions/2dc7b350-24de-47b8-ba61-6e8e9f88a019

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionValuationRingCompleteValuationDoma
import Definitions.hex_81.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrime
import Theorems.hex_da.hex_a0.Thm_P2M_GlobalTheory_ValCompletion_eval__eq_zero_iff_d5cce42156da


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]
namespace GlobalTheory.K5
theorem _root_.solution (x : O0 p) :
    (p : O0 p) ∣ x ↔ AdicCompletion.evalₐ (pI p) 1 x = 0 := by
  rw [GlobalTheory.ValCompletion.evalₐ_eq_zero_iff rfl, pow_one, map_natCast]
end GlobalTheory.K5
