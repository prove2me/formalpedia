-- Prove2me | solution 1 for GlobalTheory.Chamber.LanglandsFourier.tau_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:05:56.326583+00:00
-- url     : https://prove2.me/submissions/9042dc29-0af5-413f-b5ec-ccf394ee10c8

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_89.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonAlternatingSumZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.LanglandsFourier
variable {k : ℕ}
namespace GlobalTheory.Chamber.LanglandsFourier
theorem _root_.solution (P R : Finset (SV k)) (H : A0 k) {c : ℝ} (hc : 0 < c) : tau P R (c • H) = tau P R H := by
  unfold tau
  congr 1
  apply propext
  refine forall₂_congr fun u _ => ?_
  rw [inner_smul_right]
  exact mul_pos_iff_of_pos_left hc
end GlobalTheory.Chamber.LanglandsFourier
