-- Prove2me | solution 1 for DirichletTransform.hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:34:41.174105+00:00
-- url     : https://prove2.me/submissions/422b82d3-44d7-4bc5-bde7-3552bea712e9

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_88.hex_f4.Thm_DirichletTransform_hasSum_exp_carlsonAffineForm
public import Theorems.hex_f0.hex_6b.Thm_Complex_mvBeta_ofReal
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_f4.hex_58.Thm_DirichletTransform_ContDiffNearStdSimplex_continuousOn
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_36.hex_ed.Thm_DirichletTransform_continuous_carlsonAffineForm
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_f1.hex_8a.Thm_DirichletTransform_norm_carlsonAffineForm_le_sum_norm
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow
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
public import Theorems.hex_ab.hex_a1.Thm_ProbabilityTheory_integrableOn_regDirichletDensity_mul
public import Theorems.hex_5a.hex_cb.Thm_SeveralComplexVariables_closedPolydiscWithRadii_const
public import Theorems.hex_f8.hex_8f.Thm_SeveralComplexVariables_mem_closedPolydiscWithRadii
public import Theorems.hex_4d.hex_4e.Thm_SeveralComplexVariables_mem_polydiscWithRadii
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (z : ι → ℂ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    HasSum (fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b)
      (regCarlsonSIntegral b z) := by
  let μ := (MeasureTheory.Measure.stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)
  let C : ℝ := ∑ i, ‖z i‖
  let M : ℕ → ℝ := fun n ↦ C ^ n / Nat.factorial n
  let F : ℕ → (ι → ℝ) → ℂ := fun n u ↦
    regDirichletDensity b u * (carlsonAffineForm z u ^ n / Nat.factorial n)
  let g : (ι → ℝ) → ℂ := fun u ↦
    regDirichletDensity b u * exp (carlsonAffineForm z u)
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hM : Summable M := by
    simpa [M] using Real.summable_pow_div_factorial C
  have hdens : Integrable (fun u ↦ regDirichletDensity b u) μ := by
    change IntegrableOn (fun u ↦ regDirichletDensity b u)
      (Convexity.StdSimplex.coordinateSet ℝ ι) MeasureTheory.Measure.stdSimplexMeasure
    simpa only [mul_one] using integrableOn_regDirichletDensity_mul b hb
      (continuousOn_const : ContinuousOn (fun _ : ι → ℝ ↦ (1 : ℂ))
        (Convexity.StdSimplex.coordinateSet ℝ ι))
  have hF_meas (n : ℕ) : AEStronglyMeasurable (F n) μ := by
    exact (integrableOn_regDirichletDensity_mul b hb
      ((continuous_carlsonAffineForm z).continuousOn.pow n |>.div_const _)).1
  have hbound (n : ℕ) : ∀ᵐ u ∂μ, ‖F n u‖ ≤ M n * ‖regDirichletDensity b u‖ := by
    filter_upwards [self_mem_ae_restrict
      (μ := MeasureTheory.Measure.stdSimplexMeasure)
      (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet] with u hu
    simp only [F, M, norm_mul, norm_div, norm_natCast]
    calc
      ‖regDirichletDensity b u‖ * (‖carlsonAffineForm z u ^ n‖ / ↑n.factorial) ≤
          ‖regDirichletDensity b u‖ * (C ^ n / ↑n.factorial) := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
            rw [norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (norm_carlsonAffineForm_le_sum_norm z hu) n
      _ = C ^ n / ↑n.factorial * ‖regDirichletDensity b u‖ := by ring
  have hbound_summable : ∀ᵐ u ∂μ,
      Summable fun n ↦ M n * ‖regDirichletDensity b u‖ := by
    filter_upwards with u
    exact hM.mul_right _
  have hbound_integrable : Integrable
      (fun u ↦ ∑' n, M n * ‖regDirichletDensity b u‖) μ := by
    have heq : (fun u ↦ ∑' n, M n * ‖regDirichletDensity b u‖) =
        fun u ↦ (∑' n, M n) * ‖regDirichletDensity b u‖ := by
      funext u
      rw [tsum_mul_right]
    rw [heq]
    exact hdens.norm.const_mul _
  have hlim : ∀ᵐ u ∂μ, HasSum (fun n ↦ F n u) (g u) := by
    filter_upwards with u
    exact (hasSum_exp_carlsonAffineForm z u).mul_left (regDirichletDensity b u)
  have h := hasSum_integral_of_dominated_convergence
    (fun n u ↦ M n * ‖regDirichletDensity b u‖) hF_meas hbound
      hbound_summable hbound_integrable hlim
  have hterm (n : ℕ) : (∫ u, F n u ∂μ) =
      (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b := by
    rw [show (fun u ↦ F n u) = fun u ↦ (Nat.factorial n : ℂ)⁻¹ *
        (regDirichletDensity b u * carlsonAffineForm z u ^ n) by
      funext u
      simp [F, div_eq_mul_inv]
      ring]
    rw [integral_const_mul]
    rw [← regCarlsonDirichletAverage_pow n z hb]
    rfl
  simpa [g, μ, regCarlsonSIntegral, regCarlsonDirichletAverage,
    regDirichletIntegral] using h.congr_fun (fun n ↦ (hterm n).symm)
end DirichletTransform
