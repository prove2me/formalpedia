-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.polynomial_field_extension_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:10:32.273794+00:00
-- url     : https://prove2.me/submissions/4d316cc1-28d2-4a8f-942c-c56631a1e4e3

import Mathlib
import Definitions.hex_25.hex_b6.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_PolynomialFractionFieldDegree
import Definitions.hex_a8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PolynomialFieldExtensionDegree
import Theorems.hex_41.hex_cb.Thm_ModelDimension_polynomial_fraction_field_degree


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (κ K L I : Type) [Field κ] [Field K] [Field L] [Algebra K L] (ψ : κ ≃+* K) (T : I → L), AlgebraicIndependent K T → ∃ φ : FractionRing (MvPolynomial I κ) →+* L, (∀ a, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.C a)) = algebraMap K L (ψ a)) ∧ (∀ i, φ (algebraMap (MvPolynomial I κ) _ (MvPolynomial.X i)) = T i) ∧ (letI := φ.toAlgebra; Module.finrank (FractionRing (MvPolynomial I κ)) L) = Module.finrank (IntermediateField.adjoin K (Set.range T)) L := by
  first | exact @ModelDimension.polynomial_fraction_field_degree | exact ModelDimension.polynomial_fraction_field_degree
end _root_.GlobalTheory.CompanionTheory.Relay
