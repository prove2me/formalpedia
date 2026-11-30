-- Prove2me | solution 1 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.quadraticLiteral_different_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T18:57:43.958189+00:00
-- url     : https://prove2.me/submissions/90d64824-967e-4258-b25e-2680b390d54a

import Definitions.hex_1a.hex_fe.Def_QEC_Coding_AlgebraicGeometry_Differents_Transport
import Definitions.hex_30.hex_1e.Def_QEC_Coding_AlgebraicGeometry_Places_IntegralClosureOrder
import Definitions.hex_df.hex_74.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticLocalModels
import Definitions.hex_b8.hex_66.Def_QEC_Coding_AlgebraicGeometry_Towers_QuadraticDifferent
import Theorems.hex_10.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_algebraMap_quadraticArtinSchreierUniformizer
import Theorems.hex_de.hex_84.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralRoot
import Theorems.hex_a2.hex_37.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_quadraticArtinSchreierIntegralUniformizer
import Theorems.hex_1e.hex_85.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_coe_regularQuadraticArtinSchreierIntegralRoot
import Theorems.hex_60.hex_88.Thm_QEC_Coding_AlgebraicGeometry_F256GarciaStichtenoth_regularQuadraticArtinSchreierDifferentIdeal_eq_top
import Theorems.hex_66.hex_43.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_coe_constantsToValuationRing
import Theorems.hex_dd.hex_c6.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_regularAt_iff_mem_valuationRing
import Theorems.hex_f0.hex_f8.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_regularAt_iff_order_nonnegative
import Theorems.hex_a5.hex_7b.Thm_QEC_Coding_AlgebraicGeometry_GlobalPlace_valuationRing_isDiscreteValuationRing
import Theorems.hex_63.hex_f7.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_apply
import Theorems.hex_a6.hex_dd.Thm_QEC_Coding_AlgebraicGeometry_RatFuncDerivation_rationalDerivationEquiv_symm_apply
import Theorems.hex_c4.hex_41.Thm_QEC_Coding_AlgebraicGeometry_differentIdeal_map_algEquiv_eq
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.algebraMap_quadraticArtinSchreierUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_quadraticArtinSchreierIntegralUniformizer
attribute [local simp] QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_regularQuadraticArtinSchreierIntegralRoot
attribute [local simp] QEC.Coding.AlgebraicGeometry.GlobalPlace.coe_constantsToValuationRing
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_apply
attribute [local simp] QEC.Coding.AlgebraicGeometry.RatFuncDerivation.rationalDerivationEquiv_symm_apply



set_option autoImplicit false
open IntermediateField
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K L : Type*} [_root_.Field K] [_root_.Field L]
  [Algebra F256 K] [Algebra K L]
namespace QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
theorem _root_.solution
    (P : GlobalPlace F256 K)
    [Algebra P.valuationRing L] [IsScalarTower P.valuationRing K L]
    [IsDedekindDomain (integralClosure P.valuationRing L)]
    [Module.IsTorsionFree P.valuationRing (integralClosure P.valuationRing L)]
    (a : K) (ha : 0 ≤ P.order a)
    (y : L) (hy : y ^ 2 + y = algebraMap K L a)
    (hdegree : Module.finrank K L = 2) (hgen : K⟮y⟯ = ⊤) :
    differentIdeal P.valuationRing (integralClosure P.valuationRing L) = ⊤ := by
  let O := P.valuationRing
  let C := integralClosure O L
  letI : IsDiscreteValuationRing O := P.valuationRing_isDiscreteValuationRing
  have haO : a ∈ O := by
    by_cases hzero : a = 0
    · simpa only [hzero] using O.zero_mem
    · exact (P.regularAt_iff_mem_valuationRing a).mp
        ((P.regularAt_iff_order_nonnegative hzero).mpr ha)
  let b : O := ⟨a, haO⟩
  let hirr := quadraticRegularLiteralPolynomial_irreducible P b y hy hdegree hgen
  let S := RegularQuadraticArtinSchreierField P b hirr
  let B := RegularQuadraticArtinSchreierIntegralClosure P b hirr
  let e : S ≃ₐ[K] L := quadraticRegularLiteralEquiv P b y hy hdegree hgen
  let σ : B ≃ₐ[O] C := AlgEquiv.mapIntegralClosure (e.restrictScalars O)
  calc
    differentIdeal O C = Ideal.map σ (differentIdeal O B) :=
      (differentIdeal_map_algEquiv_eq O B C σ).symm
    _ = ⊤ := by
      rw [regularQuadraticArtinSchreierDifferentIdeal_eq_top, Ideal.map_top]
end QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
