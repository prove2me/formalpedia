-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SchurDual.negHom_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:49:15.793332+00:00
-- url     : https://prove2.me/submissions/52a852a6-e00c-4590-b2a2-75a82382ddb4

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SchurDual
open GroundTheory.Automorphic.Spherical
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.SchurDual
theorem _root_.solution (μ : Fin n → ℤ) : negHom n (monomial μ) = monomial (-μ) := by
  rw [negHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl
end GlobalTheory.CompanionTheory.SchurDual
