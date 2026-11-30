-- Prove2me | solution 1 for QEC.Coding.TannerLiftedProduct.lpsOriginalE4Ratio_original_field_root
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-07T08:33:34.381456+00:00
-- url     : https://prove2.me/submissions/57a318ff-4de9-41a7-b482-40e8d3663547

import Definitions.hex_e3.hex_f2.Def_QEC_Coding_AlgebraicGeometry_Places_ReciprocalPolynomialCoefficients
import Definitions.hex_60.hex_36.Def_QEC_Coding_ExpanderCodes_LPSOriginalHolomorphicIntegral
import Definitions.hex_36.hex_2a.Def_QEC_Coding_ExpanderCodes_LPSOriginalHolomorphicFractionRoot
import Definitions.hex_b5.hex_31.Def_QEC_Coding_ExpanderCodes_LPSOriginalNormalizationChartEvaluation
import Definitions.hex_a0.hex_2c.Def_QEC_Coding_ExpanderCodes_LPSOriginalReciprocalE4Equation
import Theorems.hex_d2.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalMeromorphicE4PowerAtLevel_apply
import Theorems.hex_c6.hex_fc.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalMeromorphicRatioEquation_root_at
import Theorems.hex_8f.hex_67.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalE4PowerHolomorphic_apply
import Theorems.hex_d3.hex_5d.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalE4PowerHolomorphic_ne_zero
import Theorems.hex_7e.hex_f7.Thm_QEC_Coding_TannerLiftedProduct_coeff_jacobiFourSquareSeries_zero
import Theorems.hex_69.hex_b7.Thm_QEC_Coding_TannerLiftedProduct_coeff_lpsTraceThetaSeries
import Theorems.hex_14.hex_6c.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_one
import Theorems.hex_e1.hex_35.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero
import Theorems.hex_ad.hex_30.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_even
import Theorems.hex_2b.hex_a6.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_eval_zero_odd
import Theorems.hex_cf.hex_af.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_one
import Theorems.hex_e6.hex_55.Thm_QEC_Coding_TannerLiftedProduct_lpsHeckePolynomial_zero
import Theorems.hex_9b.hex_a5.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalHolomorphicFraction_root_of_pointEquations
import Theorems.hex_59.hex_f2.Thm_QEC_Coding_TannerLiftedProduct_lpsOriginalMeromorphicRatioEquation_degree
import Theorems.hex_9e.hex_94.Thm_QEC_Coding_TannerLiftedProduct_lpsQuadraticE2TwistModularForm_apply
import Theorems.hex_b9.hex_d8.Thm_QEC_Coding_TannerLiftedProduct_lpsResiduePrimeAt_q
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_jacobiFourSquareSeries_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.coeff_lpsTraceThetaSeries
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_even
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_zero_odd
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_one
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_zero
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsQuadraticE2TwistModularForm_apply
attribute [local simp] QEC.Coding.TannerLiftedProduct.lpsResiduePrimeAt_q



set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold ContDiff Modular
noncomputable section
local notation "R" => LPSOriginalHolomorphicRing
local notation "H" => LPSOriginalHolomorphicFractionField
local notation "P" => Polynomial ℂ
namespace QEC.Coding.TannerLiftedProduct
theorem _root_.solution
    (N : ℕ) [NeZero N] (k : ℕ) (A : LPSOriginalMeromorphicLevelForm N k) :
    (lpsOriginalMeromorphicRatioEquation N k A
      (lpsOriginalMeromorphicE4PowerAtLevel N k)).eval₂
      ((algebraMap R H).comp lpsOriginalJHolomorphicEval.toRingHom)
      ((algebraMap R H (lpsOriginalLevelFormHolomorphic N k A)) /
        (algebraMap R H (lpsOriginalE4PowerHolomorphic k))) = 0 := by
  let Φ := lpsOriginalMeromorphicRatioEquation N k A
    (lpsOriginalMeromorphicE4PowerAtLevel N k)
  let p := Φ.map lpsOriginalJHolomorphicEval.toRingHom
  have hr := lpsOriginalHolomorphicFraction_root_of_pointEquations p
    (Nat.card (LPSOriginalMeromorphicCosets N))
    (Polynomial.natDegree_map_le.trans (lpsOriginalMeromorphicRatioEquation_degree N k A
      (lpsOriginalMeromorphicE4PowerAtLevel N k)))
    (lpsOriginalLevelFormHolomorphic N k A)
    (lpsOriginalE4PowerHolomorphic k)
    (lpsOriginalE4PowerHolomorphic_ne_zero k) ?_
  · dsimp only [p] at hr
    rw [Polynomial.eval₂_map] at hr
    exact hr
  · intro τ hb
    let e := lpsOriginalHolomorphicPointEvaluation τ
    have he : e.comp lpsOriginalJHolomorphicEval.toRingHom =
        Polynomial.evalRingHom (lpsOriginalJInvariant τ) := by
      apply RingHom.ext
      intro q
      exact lpsOriginalJHolomorphicEval_apply q τ
    dsimp only [p]
    rw [Polynomial.eval₂_map, he]
    apply lpsOriginalMeromorphicRatioEquation_root_at N k A
      (lpsOriginalMeromorphicE4PowerAtLevel N k) τ
    rw [lpsOriginalMeromorphicE4PowerAtLevel_apply,
      lpsOriginalE4PowerHolomorphic_apply]
    change A τ = (ModularForm.E₄ τ^3)^k * (A τ / (ModularForm.E₄ τ^3)^k)
    rw [mul_div_cancel₀]
    exact (lpsOriginalE4PowerHolomorphic_apply k τ) ▸ hb
end QEC.Coding.TannerLiftedProduct
