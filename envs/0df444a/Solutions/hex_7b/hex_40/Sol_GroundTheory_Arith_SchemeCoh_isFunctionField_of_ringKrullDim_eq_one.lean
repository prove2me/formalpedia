-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isFunctionField_of_ringKrullDim_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:32:32.490438+00:00
-- url     : https://prove2.me/submissions/7d81a3fb-aeed-49e3-b4fc-61bd59c05e7d

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_e4.hex_9d.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveFunctionField
import Theorems.hex_e8.hex_65.Thm_GroundTheory_Arith_SchemeCoh_trdeg_eq_one_of_ringKrullDim_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable (k R K : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
  [Algebra.FiniteType k R] [Field K] [Algebra R K] [IsFractionRing R K] [Algebra k K]
  [IsScalarTower k R K]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (hR : ringKrullDim R = 1) :
    GroundTheory.FunctionField.IsFunctionField k K := by
  have htr := trdeg_eq_one_of_ringKrullDim_eq_one k R K hR
  have : Algebra.Transcendental k K := by
    rw [← trdeg_ne_zero_iff, htr]
    exact one_ne_zero
  obtain ⟨x, hx⟩ := Algebra.Transcendental.transcendental (R := k) (A := K)
  refine ⟨x, hx, ?_⟩
  have hbx : IsTranscendenceBasis k ((↑) : ({x} : Set K) → K) :=
    AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
      ((algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set K))).2 hx)
      (by rw [htr, Cardinal.mk_singleton])
  have halg := hbx.isAlgebraic_field
  rw [Subtype.range_coe] at halg
  have : Algebra.EssFiniteType R K :=
    Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors R)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k R K
  have : Algebra.EssFiniteType (IntermediateField.adjoin k {x}) K :=
    Algebra.EssFiniteType.of_comp k _ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic
end GroundTheory.Arith.SchemeCoh
