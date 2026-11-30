-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalFilledNoInteriorPole_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T06:28:47.130102+00:00
-- url     : https://prove2.me/submissions/56ebc27a-027b-4c56-bedc-1a4833bb1cbd

import Definitions.hex_69.hex_40.Def_QEC_Coding_AlgebraicGeometry_Places_MeromorphicManifoldNormalForm
import Definitions.hex_60.hex_36.Def_QEC_Coding_ExpanderCodes_LPSOriginalHolomorphicIntegral
import Definitions.hex_b3.hex_c0.Def_QEC_Coding_ExpanderCodes_LPSOriginalCompactMeromorphicDifferentialComparison
import Definitions.hex_4d.hex_10.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizedIntegral
import Theorems.hex_d2.hex_6f.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalNormalizedFilledFunction_restriction
import Theorems.hex_d2.hex_8e.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalNormalizedFilledFunction_upstairs_holomorphic
import Theorems.hex_4f.hex_c9.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalFilledHolomorphic_integral


set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Filter Topology Set
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
open QEC.Coding.AlgebraicGeometry.MeromorphicGerms
noncomputable section
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (hN : 4 ∣ N) (F : LPSOriginalFilledCurve N → ℂ)
    (hF : lpsOriginalFilledChartMeromorphic N hN F)
    (hno : letI := lpsOriginalFilledTopology N
      letI := lpsOriginalFilledChartedSpace N hN
      ∀ x : MulAction.orbitRel.Quotient
        (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
      0 ≤ meromorphicOrderAt (F ∘ (chartAt ℂ (Sum.inl x : LPSOriginalFilledCurve N)).symm)
        (chartAt ℂ (Sum.inl x : LPSOriginalFilledCurve N) (Sum.inl x))) :
    letI := ((lpsOriginalFullMeromorphicJFractionEmbedding N hN).comp
      (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)))).toAlgebra
    IsIntegral (Polynomial ℂ) (lpsOriginalFilledMeromorphicRestriction N hN F hF) := by
  have hi := lpsOriginalFilledHolomorphic_integral N hN
    (lpsOriginalNormalizedFilledFunction N hN F)
    (lpsOriginalNormalizedFilledFunction_meromorphic N hN F hF)
    (lpsOriginalNormalizedFilledFunction_upstairs_holomorphic N hN F hF hno)
  rwa [lpsOriginalNormalizedFilledFunction_restriction] at hi
end QEC.Coding.TannerLiftedProduct
