-- Prove2me | solution 1 for GlobalTheory.T.existsUnique_hasPAdicPowerSeriesValue_of_diffCoeffs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:50:39.835486+00:00
-- url     : https://prove2.me/submissions/4c535b4f-d34b-47c7-9b60-92ec29426ccc

import Mathlib
import Definitions.hex_8b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffs
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueHasPAdicPowerSeriesValueOfDiffCoeffsStatement
import Theorems.hex_bc.hex_86.Thm_GlobalTheory_QLog_existsUnique_hasVal_of_dIn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ f : MvPowerSeries σ Q, DIn (⊤ : Ideal B) f → ∃! q : Q, HasVal p z f q := by
  first | exact @GlobalTheory.QLog.existsUnique_hasVal_of_dIn | exact GlobalTheory.QLog.existsUnique_hasVal_of_dIn | (intros; apply GlobalTheory.QLog.existsUnique_hasVal_of_dIn <;> assumption)
end _root_.GlobalTheory.T
