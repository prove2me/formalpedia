-- Prove2me | solution 1 for GlobalTheory.T.invariantDerivationFormalGroupLaw_isLinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:31:17.425476+00:00
-- url     : https://prove2.me/submissions/06d054f2-6c63-46c9-8d82-d0e131dcb97e

import Mathlib
import Definitions.hex_d9.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinear
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Theorems.hex_78.hex_f6.Thm_GlobalTheory_LawDer_Linear_invDer_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → ∀ u : Fin d → R, (∀ F G : MvPowerSeries (Fin d) R, invDer μ u (F + G) = invDer μ u F + invDer μ u G) ∧ (∀ (a : R) (F : MvPowerSeries (Fin d) R), invDer μ u (a • F) = a • invDer μ u F) ∧ ∀ a : R, invDer μ u (C a) = 0 := by
  first | exact @GlobalTheory.LawDer.Linear.invDer_linear | exact GlobalTheory.LawDer.Linear.invDer_linear | (intros; apply GlobalTheory.LawDer.Linear.invDer_linear <;> assumption)
end _root_.GlobalTheory.T
