-- Prove2me | solution 1 for GlobalTheory.T.coeff_sumElim_powerSeriesSwapVariableGroups
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:07:27.446575+00:00
-- url     : https://prove2.me/submissions/abbf6658-fe52-4052-87ab-fbd412301ad7

import Mathlib
import Definitions.hex_de.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumElimPowerSeriesSwapVariableGroups
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_58.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSumElimPowerSeriesSwapVariableGroupsStatement
import Theorems.hex_bd.hex_f6.Thm_GlobalTheory_SwapCoeff_coeff_swap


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) R) (a e : Fin d →₀ ℕ), coeff (Finsupp.sumElim a e) (swap c) = coeff (Finsupp.sumElim e a) c := by
  first | exact @GlobalTheory.SwapCoeff.coeff_swap | exact GlobalTheory.SwapCoeff.coeff_swap | (intros; apply GlobalTheory.SwapCoeff.coeff_swap <;> assumption)
end _root_.GlobalTheory.T
