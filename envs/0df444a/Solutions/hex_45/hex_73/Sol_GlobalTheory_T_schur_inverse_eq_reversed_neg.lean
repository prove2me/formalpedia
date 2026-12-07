-- Prove2me | solution 1 for GlobalTheory.T.schur_inverse_eq_reversed_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:23.37364+00:00
-- url     : https://prove2.me/submissions/976114ae-93d9-49aa-8f82-19dc8cffd345

import Mathlib
import Definitions.hex_a1.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNeg
import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_ec.hex_c2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_CauchyVariationInequality
import Definitions.hex_31.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurInverseEqReversedNegStatement
import Theorems.hex_e4.hex_45.Thm_GlobalTheory_CompanionTheory_SchurDual_evalAt_inv_schur
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (z : Fin n → ℂˣ) (l : Fin n → ℤ), Spherical.evalAt (fun i => (z i)⁻¹) (Spherical.schur l) = Spherical.evalAt z (Spherical.schur (fun i => -l (Fin.rev i))) := by
  first | exact @GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur | exact GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur | (intros; apply GlobalTheory.CompanionTheory.SchurDual.evalAt_inv_schur <;> assumption)
end _root_.GlobalTheory.T
