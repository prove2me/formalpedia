-- Prove2me | solution 1 for DirichletTransform.TwoVariable.sub_mul_regRContinued_neg_one_one_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:12.098711+00:00
-- url     : https://prove2.me/submissions/a75bd42e-f400-409f-ae4a-cc579beb5f9f

module
public import Definitions.hex_9a.hex_5b.Def_Carlson_TwoVariable_R_Basic
public import Definitions.hex_f6.hex_b0.Def_Carlson_TwoVariable_RPolynomial_Basic
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_cf.hex_83.Def_Carlson_TwoVariable_R
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_61.hex_32.Thm_Convexity_StdSimplex_continuous_map
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_17.hex_b3.Thm_DirichletTransform_TwoVariable_pair_comp_swap
public import Theorems.hex_2c.hex_7b.Thm_DirichletTransform_TwoVariable_pair_one
public import Theorems.hex_9d.hex_2c.Thm_DirichletTransform_TwoVariable_pair_zero
public import Theorems.hex_d5.hex_a9.Thm_DirichletTransform_TwoVariable_sum_pair
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_ae.hex_47.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_continued
public import Theorems.hex_50.hex_69.Thm_DirichletTransform_carlsonRightHalfPlane_subset_slitPlane
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_9e.hex_1b.Thm_DirichletTransform_stdSimplexCoordMap_face_apply_self
public import Theorems.hex_52.hex_1e.Thm_DirichletTransform_stdSimplexTangentVector_self
public import Theorems.hex_2b.hex_49.Thm_DirichletTransform_sum_addDirichletUnit
public import Theorems.hex_63.hex_a0.Thm_DirichletTransform_sum_stdSimplexTangentVector
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Complex.mvBeta_ofReal
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] DirichletTransform.TwoVariable.pair_comp_swap
attribute [local simp] DirichletTransform.TwoVariable.pair_one
attribute [local simp] DirichletTransform.TwoVariable.pair_zero
attribute [local simp] DirichletTransform.TwoVariable.sum_pair
attribute [local simp] DirichletTransform.carlsonAffineForm_perm
attribute [local simp] DirichletTransform.carlsonEulerPoissonOperator_self
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.dirichletConvergenceRegion_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] DirichletTransform.stdSimplexCoordMap_face_apply_self
attribute [local simp] DirichletTransform.stdSimplexTangentVector_self
attribute [local simp] DirichletTransform.sum_addDirichletUnit
attribute [local simp] DirichletTransform.sum_stdSimplexTangentVector
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] SeveralComplexVariables.closedPolydiscWithRadii_const
attribute [local simp] SeveralComplexVariables.mem_closedPolydiscWithRadii
attribute [local simp] SeveralComplexVariables.mem_polydiscWithRadii
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    (y - x) * regCarlsonRContinued (-1) (pair x y) hz (pair 1 1) = log y - log x := by
  let q : ℂ → ℝ → ℂ := fun z u => (1 - u : ℂ) + (u : ℂ) * z
  have hq (z : ℂ) (hz : 0 < z.re) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
      q z u ∈ slitPlane := by
    apply carlsonRightHalfPlane_subset_slitPlane
    change 0 < ((1 - u : ℂ) + (u : ℂ) * z).re
    simp only [add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
    by_cases h : u = 0
    · simp [h]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2)
        (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm h)) hz)
  have hx : 0 < x.re := hz 0
  have hy : 0 < y.re := hz 1
  let K : ℝ → ℂ := fun u => (q x u)⁻¹ * (q y u)⁻¹
  have hK : ContinuousOn K (Set.Icc 0 1) := by
    apply ContinuousOn.mul
    · exact (by fun_prop : Continuous (q x)).continuousOn.inv₀
        (fun u hu => slitPlane_ne_zero (hq x hx hu))
    · exact (by fun_prop : Continuous (q y)).continuousOn.inv₀
        (fun u hu => slitPlane_ne_zero (hq y hy hu))
  have hd (z : ℂ) (u : ℝ) : HasDerivAt (q z) (z - 1) u := by
    have h := (hasDerivAt_id u).ofReal_comp
    simpa [q, Pi.add_def, Pi.sub_def, sub_eq_add_neg, add_comm] using
      ((hasDerivAt_const u (1 : ℂ)).sub h).add (h.mul_const z)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => log (q y u) - log (q x u))
    (f' := fun u => (y - x) * K u) (a := (0 : ℝ)) (b := 1)
    (fun u hu => by
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h := ((hd y u).clog_real (hq y hy hu)).sub ((hd x u).clog_real (hq x hx hu))
      have heq : (y - 1) / q y u - (x - 1) / q x u = (y - x) * K u := by
        dsimp only [K]
        have hqx := slitPlane_ne_zero (hq x hx hu)
        have hqy := slitPlane_ne_zero (hq y hy hu)
        field_simp
        dsimp only [q]
        ring
      rwa [heq] at h)
    ((hK.const_mul (y - x)).intervalIntegrable_of_Icc zero_le_one)
  have hI : carlsonRUnitIntervalIntegral 1 1 (pair 1 1) (pair x y) =
      regCarlsonRContinued (-1) (pair x y) hz (pair 1 1) := by
    simpa using carlsonRUnitIntervalIntegral_eq_gamma_mul_continued
      (a := 1) (a' := 1) (b := pair 1 1) (by norm_num) (by norm_num)
      (by simp) hz
  have hIK : carlsonRUnitIntervalIntegral 1 1 (pair 1 1) (pair x y) =
      ∫ u : ℝ in (0 : ℝ)..1, K u := by
    rw [intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    simp [carlsonRUnitIntervalIntegral, K, q, Fin.prod_univ_two, pair, cpow_neg_one]
  rw [← hI, hIK]
  simpa [q, intervalIntegral.integral_const_mul] using H
end DirichletTransform.TwoVariable
