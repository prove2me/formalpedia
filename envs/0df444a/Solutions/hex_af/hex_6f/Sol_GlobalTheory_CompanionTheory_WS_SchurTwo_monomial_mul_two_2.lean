-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.WS.SchurTwo.monomial_mul_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:56:48.496655+00:00
-- url     : https://prove2.me/submissions/9737a6c0-addb-4f9b-957d-7be56806afcd

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_a2.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetInd
import Definitions.hex_60.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchurPolynomialGL2Sum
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
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WS GlobalTheory.CompanionTheory.WS.SchurTwo
open GroundTheory.Automorphic.Spherical
theorem solution (a b c d : ℤ) :
    (monomial ![a, b] : LaurentRing 2) * monomial ![c, d] = monomial ![a + c, b + d] := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
