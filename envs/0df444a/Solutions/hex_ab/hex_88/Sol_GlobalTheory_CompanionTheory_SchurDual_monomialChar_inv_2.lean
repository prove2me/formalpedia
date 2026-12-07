-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.SchurDual.monomialChar_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T02:13:33.278075+00:00
-- url     : https://prove2.me/submissions/48d5ab55-cb47-41ff-9e37-f7a5ddae3272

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
theorem solution (l : Fin n → ℤ) (z : Fin n → ℂˣ) :
    monomialChar l (fun i => (z i)⁻¹) = monomialChar (-l) z := by 
  simp [monomialChar, _root_.inv_zpow, _root_.zpow_neg]
