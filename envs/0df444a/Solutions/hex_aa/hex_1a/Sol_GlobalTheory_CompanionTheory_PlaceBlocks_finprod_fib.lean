-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaceBlocks.finprod_fib
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:47:29.619019+00:00
-- url     : https://prove2.me/submissions/4e349afc-4625-4fcd-81f0-5edc38ede3f7

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_3a.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedSatake
import Definitions.hex_6b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RegularGroup
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaceBlocks
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.PlaceBlocks
theorem _root_.solution {M : Type*} [CommMonoid M] (f : PlK K → M) (v : Pl) :
    ∏ᶠ w : {w : PlK K // w.asIdeal.LiesOver v.asIdeal}, f w.1 = ∏ w ∈ fib K v, f w := by
  exact (finprod_set_coe_eq_finprod_mem (f := f) {w : PlK K | w.asIdeal.LiesOver v.asIdeal}).trans
    (finprod_mem_eq_finite_toFinset_prod f (finite_over (K := K) v))
end GlobalTheory.CompanionTheory.PlaceBlocks
