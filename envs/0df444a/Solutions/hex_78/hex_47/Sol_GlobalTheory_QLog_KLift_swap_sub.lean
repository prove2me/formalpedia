-- Prove2me | solution 1 for GlobalTheory.QLog.KLift.swap_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:45:43.466524+00:00
-- url     : https://prove2.me/submissions/88bd5668-f26b-4b1c-99a4-cf9b50690e37

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_b0.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffCoeffsInIdealSubstOfConstantCoeffZero
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSubInOfCob2InStatement
import Definitions.hex_95.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupLawCoboundarySymmCocycleModStatement
import Definitions.hex_19.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedInOfQuasiLogarithmStatement
import Definitions.hex_bb.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftQuasiLogarithmAlongPdThickening
import Theorems.hex_02.hex_4e.Thm_GlobalTheory_QLog_KLift_powerSeriesEvalTwoGroups_sub
import Theorems.hex_65.hex_5d.Thm_GlobalTheory_CobLin_powerSeriesEvalTwoGroups_sub
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_Katz_CobCob_powerSeriesEvalTwoGroups_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.QLog GlobalTheory.QLog.KLift
variable {R S : Type} [CommRing R] [CommRing S] {d : ℕ}
namespace GlobalTheory.QLog.KLift
theorem _root_.solution (a b : MvPowerSeries (Fin d ⊕ Fin d) R) : swap (a - b) = swap a - swap b :=
  powerSeriesEvalTwoGroups_sub a b _ _ (fun _ => constantCoeff_X _) (fun _ => constantCoeff_X _)
end GlobalTheory.QLog.KLift
