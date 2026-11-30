-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalIntegerInfinityChart_rationalSmooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T11:21:21.685292+00:00
-- url     : https://prove2.me/submissions/a270f550-805a-4fe6-8800-15d69b59f5e1

import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Definitions.hex_4d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_CharZeroCurveSmoothness
import Definitions.hex_84.hex_d4.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerFlatModel
import Definitions.hex_b2.hex_15.Def_QEC_Coding_ExpanderCodes_LPSOriginalLocalKaehlerInjective
import Definitions.hex_94.hex_e4.Def_QEC_Coding_ExpanderCodes_LPSOriginalGlobalNormalizationComparison
import Definitions.hex_0d.hex_1e.Def_QEC_Coding_ExpanderCodes_LPSOriginalCharacteristicZeroSmooth
import Theorems.hex_b5.hex_6a.Thm_QEC_Coding_AlgebraicGeometry_dedekindFiniteType_smoothCharZero
import Theorems.hex_63.hex_9e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalGeneratedFunctionFieldQ_finiteDimensional


set_option autoImplicit false
open scoped TensorProduct
open CategoryTheory AlgebraicGeometry
open CategoryTheory AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hpos : 0 < N) :
    letI : Algebra ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) :=
      Ring.toIntAlgebra _
    letI : SMul ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) := Algebra.toSMul
    letI : Module ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) := Algebra.toModule
    Algebra.Smooth ℚ (ℚ ⊗[ℤ] lpsOriginalIntegerNormalInfinityChart N hpos) := by
  let : Algebra ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) := Ring.toIntAlgebra _
  let : SMul ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) := Algebra.toSMul
  let : Module ℤ (lpsOriginalIntegerNormalInfinityChart N hpos) := Algebra.toModule
  let := lpsOriginalJFractionEmbeddingQ.toAlgebra
  let J := FractionRing (Polynomial ℚ)
  let F := lpsOriginalGeneratedFunctionFieldQ N hpos
  let : Algebra (Polynomial ℚ) J := lpsOriginalReciprocalBaseQAlgebra
  let : SMul (Polynomial ℚ) J := Algebra.toSMul
  let : Module (Polynomial ℚ) J := Algebra.toModule
  let : IsFractionRing (Polynomial ℚ) J := lpsOriginalReciprocalBaseQ_isFractionRing
  let : Algebra (Polynomial ℚ) F :=
    (lpsOriginalReciprocalRationalFieldPolynomialMap N hpos).toAlgebra
  let : IsScalarTower (Polynomial ℚ) J F := .of_algebraMap_eq' rfl
  let : IsScalarTower ℚ (Polynomial ℚ) F := inferInstance
  let : FiniteDimensional J F := lpsOriginalGeneratedFunctionFieldQ_finiteDimensional N hpos
  let R := integralClosure (Polynomial ℚ) F
  let : Algebra ℚ R := (R.restrictScalars ℚ).algebra
  let : IsDedekindDomain R := integralClosure.isDedekindDomain (Polynomial ℚ) J F
  let : Module.Finite (Polynomial ℚ) R :=
    IsIntegralClosure.finite (A := Polynomial ℚ) («K» := J) (L := F) R
  let : Algebra.FiniteType ℚ R := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℚ (Polynomial ℚ))
    (inferInstance : Algebra.FiniteType (Polynomial ℚ) R)
  let : Algebra.Smooth ℚ R :=
    QEC.Coding.AlgebraicGeometry.dedekindFiniteType_smoothCharZero ℚ R
  exact Algebra.Smooth.of_equiv
    (lpsOriginalIntegerInfinityNormalizationRationalTensorAlgEquiv N hpos).symm
end QEC.Coding.TannerLiftedProduct
