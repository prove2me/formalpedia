-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_integrable_monoForm_488fe8fe78be
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:49:26.707699+00:00
-- url     : https://prove2.me/submissions/bca31df9-8feb-4d73-8ca2-e135173e0c75

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_dd.hex_c0.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_ChiPSt
import Definitions.hex_89.hex_86.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_SupStMonoNormSqPos
import Definitions.hex_bd.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_SphericalMonomials_GaussSt
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_76.hex_29.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStE
import Definitions.hex_49.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMonomialDegree
import Theorems.hex_e4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_comp_ptEquiv_b1c0bee23adb
import Theorems.hex_76.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_gaussMeasure_eq_1a7bc834dc20
import Theorems.hex_55.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_secFun_monoForm_8fe4b52fd173
import Theorems.hex_de.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MonomialDegree_fs_rho_ptEquiv_c79e9bf51b1e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_a2.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_adtEnum_sum
import Theorems.hex_33.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_norm_monoC_sq_le
import Theorems.hex_f0.hex_27.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_continuous_f
import Theorems.hex_77.hex_94.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_continuous_sqN
import Theorems.hex_83.hex_20.Thm_ReciprocityTheory_GeometryOfNumbersTheory_sphMonom_sqN_nonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Module
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
theorem _root_.solution (D n : ℕ) (i j : Fin (Finset.Nat.antidiagonalTuple (D + 1) n).card) :
    Integrable (fun z => starRingEnd ℂ (secFun (monoForm D n i) z) * secFun (monoForm D n j) z *
      (wgt (fsMetric (Ix (Fin (D + 1)))) n z : ℂ)) (gaussMeasure (Ix (Fin (D + 1)))) := by
  rw [gaussMeasure_eq, integrable_map_equiv]
  have hfun : (fun z => starRingEnd ℂ (secFun (monoForm D n i) z) * secFun (monoForm D n j) z *
      (wgt (fsMetric (Ix (Fin (D + 1)))) n z : ℂ)) ∘ ptEquiv D = fun w =>
      starRingEnd ℂ (monoC (adtEnum D n i) w) * monoC (adtEnum D n j) w *
        ((((Real.sqrt (sqN w)) ^ (2 * n))⁻¹ : ℝ) : ℂ) := by
    funext w
    simp only [Function.comp, secFun_monoForm, comp_ptEquiv, wgt, fs_rho_ptEquiv]
  rw [hfun]
  refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((sphMonom_continuous_f _ _).measurable.mul (Complex.measurable_ofReal.comp
      ((sphMonom_continuous_sqN.measurable.sqrt.pow_const _).inv))).aestronglyMeasurable
  · have ha := norm_monoC_sq_le (adtEnum D n i) w
    have hb := norm_monoC_sq_le (adtEnum D n j) w
    rw [adtEnum_sum] at ha hb
    have hs : 0 ≤ sqN w := sphMonom_sqN_nonneg w
    have hS : Real.sqrt (sqN w) ^ (2 * n) = sqN w ^ n := by rw [pow_mul, Real.sq_sqrt hs]
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs, hS,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hs n))]
    have h0 : 0 ≤ ‖monoC (adtEnum D n i) w‖ * ‖monoC (adtEnum D n j) w‖ := by positivity
    have hq : 0 ≤ sqN w ^ n := pow_nonneg hs n
    have h2 : (‖monoC (adtEnum D n i) w‖ * ‖monoC (adtEnum D n j) w‖) ^ 2 ≤ (sqN w ^ n) ^ 2 := by
      rw [mul_pow, sq (sqN w ^ n)]
      exact mul_le_mul ha hb (by positivity) hq
    have hP : ‖monoC (adtEnum D n i) w‖ * ‖monoC (adtEnum D n j) w‖ ≤ sqN w ^ n := by nlinarith
    rcases hq.eq_or_lt with h | h
    · rw [← h, inv_zero, mul_zero]
      norm_num
    · rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ hP h.le
end GroundTheory.Heights₂.Heights.HilbertSamuel.MonomialDegree
