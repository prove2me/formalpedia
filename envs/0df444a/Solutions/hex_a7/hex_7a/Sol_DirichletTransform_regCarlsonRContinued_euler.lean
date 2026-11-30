-- Prove2me | solution 1 for DirichletTransform.regCarlsonRContinued_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:44:03.148707+00:00
-- url     : https://prove2.me/submissions/a96cffe3-d57c-4017-906d-d307aa31894d

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
public import Theorems.hex_da.hex_d5.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_inv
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
public import Theorems.hex_c8.hex_68.Thm_DirichletTransform_analyticAt_regCarlsonRContinued_comp
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_ae.hex_47.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq_gamma_mul_continued
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_0a.hex_6b.Thm_DirichletTransform_regCarlsonRContinued_eq_integral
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


section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem regCarlsonRContinued_euler_of_pos
    {a a' : ℂ} {b z : ι → ℂ} (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i) (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued (-a) z hz b =
      (∏ i, z i ^ (-b i)) *
        regCarlsonRContinued (-a') (fun i => (z i)⁻¹) (carlsonRVariableDomain_inv hz) b := by
  apply mul_left_cancel₀ (mul_ne_zero (Gamma_ne_zero_of_re_pos ha) (Gamma_ne_zero_of_re_pos ha'))
  rw [← carlsonRUnitIntervalIntegral_eq_gamma_mul_continued ha ha' hsum hz,
    carlsonRUnitIntervalIntegral_inv a a' b hz,
    carlsonRUnitIntervalIntegral_eq_gamma_mul_continued ha' ha
      (by simpa [add_comm] using hsum) (carlsonRVariableDomain_inv hz)]
  ring
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t z hz b =
      (∏ i, z i ^ (-b i)) * regCarlsonRContinued (-(∑ i, b i) - t)
        (fun i => (z i)⁻¹) (carlsonRVariableDomain_inv hz) b := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    have hzero (t : ℂ) (z : ι → ℂ) (hz : z ∈ carlsonRVariableDomain) :
        regCarlsonRContinued t z hz b = 0 := by
      rw [regCarlsonRContinued_eq_integral t hz (by intro i; exact isEmptyElim i)]
      simp [regCarlsonRIntegral, regCarlsonDirichletAverage, regDirichletIntegral]
    simp [hzero]
  | inr hι =>
    let L : (Option ι → ℂ) → ℂ := fun p =>
      regCarlsonRContinued (p none) z hz (fun i => p (some i))
    let R : (Option ι → ℂ) → ℂ := fun p =>
      (∏ i, z i ^ (-p (some i))) * regCarlsonRContinued
        (-(∑ i, p (some i)) - p none) (fun i => (z i)⁻¹)
        (carlsonRVariableDomain_inv hz) (fun i => p (some i))
    have hcoord (p : Option ι → ℂ) (i : Option ι) :
        AnalyticAt ℂ (fun q : Option ι → ℂ => q i) p :=
      (ContinuousLinearMap.proj i : (Option ι → ℂ) →L[ℂ] ℂ).analyticAt p
    have hleft : AnalyticOnNhd ℂ L Set.univ := by
      intro p _
      exact analyticAt_regCarlsonRContinued_comp hz (hcoord p none)
        (analyticAt_pi_iff.mpr (fun i => hcoord p (some i)))
    have hright : AnalyticOnNhd ℂ R Set.univ := by
      intro p _
      apply AnalyticAt.mul
      · apply Finset.analyticAt_fun_prod
        intro i _
        simp only [cpow_def_of_ne_zero (ne_zero_of_re_pos (hz i))]
        exact (analyticAt_const.mul (hcoord p (some i)).neg).cexp
      · apply analyticAt_regCarlsonRContinued_comp (carlsonRVariableDomain_inv hz)
        · exact (Finset.analyticAt_fun_sum _ (fun i _ => hcoord p (some i))).neg.sub (hcoord p none)
        · exact analyticAt_pi_iff.mpr (fun i => hcoord p (some i))
    let o : Option ι → ℂ := fun i => i.elim (-1) (fun _ => 2)
    have hpos : ∀ᶠ p : Option ι → ℂ in 𝓝 o,
        0 < (-p none).re ∧ 0 < ((∑ i, p (some i)) + p none).re := by
      have hopen : IsOpen {p : Option ι → ℂ |
          0 < (-p none).re ∧ 0 < ((∑ i, p (some i)) + p none).re} := by
        exact (isOpen_lt continuous_const (by fun_prop :
          Continuous (fun p : Option ι → ℂ => (-p none).re))).inter
          (isOpen_lt continuous_const (by fun_prop :
            Continuous (fun p : Option ι → ℂ => ((∑ i, p (some i)) + p none).re)))
      apply hopen.eventually_mem
      have hc : 0 < Fintype.card ι := Fintype.card_pos
      have hc' : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hc
      change 0 < (-(-1 : ℂ)).re ∧ 0 < ((∑ _ : ι, (2 : ℂ)) + -1).re
      norm_num
      linarith
    have hevent : L =ᶠ[𝓝 o] R := by
      filter_upwards [hpos] with p hp
      have h := regCarlsonRContinued_euler_of_pos hp.1 hp.2
        (show -p none + ((∑ i, p (some i)) + p none) = ∑ i, p (some i) by ring) hz
      dsimp only [L, R]
      simpa only [neg_neg, neg_add, sub_eq_add_neg] using h
    exact congrFun (hleft.eq_of_eventuallyEq hright hevent) (fun i => i.elim t b)
end DirichletTransform
