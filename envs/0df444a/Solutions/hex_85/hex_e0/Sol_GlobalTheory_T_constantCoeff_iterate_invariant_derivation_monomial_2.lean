-- Prove2me | solution 2 for GlobalTheory.T.constantCoeff_iterate_invariant_derivation_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:53:44.522908+00:00
-- url     : https://prove2.me/submissions/54903303-b5bb-4248-968c-906f9517546c

import Mathlib
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomial
import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIterateInvariantDerivationMonomialStatement
import Theorems.hex_62.hex_94.Thm_GlobalTheory_LawDer_MonoIter_constantCoeff_iterate_invDer_monomial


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R), (∀ i, constantCoeff (μ i) = 0) → op μ (fun i => (X i : MvPowerSeries (Fin d) R)) (fun _ => 0) = (fun i => X i) → (∀ i, swap (μ i) = μ i) → ∀ (u : Fin d → R) (α : Fin d →₀ ℕ), constantCoeff ((invDer μ u)^[α.degree] (monomial α (1 : R))) = (α.degree.factorial : R) * ∏ i, u i ^ α i := by
  first | exact @GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial | exact GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial | (intros; apply GlobalTheory.LawDer.MonoIter.constantCoeff_iterate_invDer_monomial <;> assumption)
end _root_.GlobalTheory.T
