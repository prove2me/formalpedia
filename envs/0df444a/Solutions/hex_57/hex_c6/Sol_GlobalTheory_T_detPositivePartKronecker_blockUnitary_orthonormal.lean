-- Prove2me | solution 1 for GlobalTheory.T.detPositivePartKronecker_blockUnitary_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:19:34.675087+00:00
-- url     : https://prove2.me/submissions/942276c3-b8b2-436c-b267-d6dac1fa6f63

import Mathlib
import Definitions.hex_1b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormal
import Mathlib
import Definitions.hex_e6.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HalfLinearCocycle
import Definitions.hex_4b.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitaryOnTheta
import Definitions.hex_0f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetPositivePartKroneckerBlockUnitaryOrthonormalStatement
import Theorems.hex_c5.hex_3f.Thm_GlobalTheory_PlusDetONB_detPlus_onb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.IndefR.Datum Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n m : ℕ} (GS sS BS κS : Matrix (Fin n) (Fin n) ℂ) (GT sT BT κT : Matrix (Fin m) (Fin m) ℂ) (pS pT : ℕ), pS ≤ n → pT ≤ m → IsONBasis GS sS BS pS → IsONBasis GT sT BT pT → IsKMat pS κS → IsKMat pT κT → GlobalTheory.WeilParts.detPlus sS sT (BS * κS * BS⁻¹)⁻¹ (BT * κT * BT⁻¹) = detPos pT κT ^ pS * detNeg pT κT ^ (n - pS) * (detPos pS κS ^ pT)⁻¹ * (detNeg pS κS ^ (m - pT))⁻¹ := by
  first | exact @GlobalTheory.PlusDetONB.detPlus_onb | exact GlobalTheory.PlusDetONB.detPlus_onb | (intros; apply GlobalTheory.PlusDetONB.detPlus_onb <;> assumption)
end _root_.GlobalTheory.T
