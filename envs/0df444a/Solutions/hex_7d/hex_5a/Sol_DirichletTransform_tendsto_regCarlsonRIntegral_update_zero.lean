-- Prove2me | solution 1 for DirichletTransform.tendsto_regCarlsonRIntegral_update_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:26:00.979072+00:00
-- url     : https://prove2.me/submissions/40307e86-f46c-4867-a25e-9fc1cdd39051

module
public import Definitions.hex_8b.hex_39.Def_Carlson_R_IntegralEvaluation
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_fa.hex_02.Def_Carlson_R_SmallVariable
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
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_92.hex_68.Thm_DirichletTransform_carlsonRUnitIntervalIntegral_eq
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
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
@[expose] public section
noncomputable section CarlsonR
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private lemma unitIntervalIntegral_eq_gamma_mul_reg
    {κ : Type*} [Fintype κ] {a a' : ℂ} {b z : κ → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re) (hsum : a + a' = ∑ j, b j)
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    carlsonRUnitIntervalIntegral a a' b z =
      (Gamma a * Gamma a') * regCarlsonRIntegral (-a) b z := by
  rw [carlsonRUnitIntervalIntegral_eq ha ha' hsum hb hz,
    betaIntegral_eq_Gamma_mul_div _ _ ha ha', carlsonRIntegral, ← hsum]
  have hG := Gamma_ne_zero_of_re_pos (show 0 < (a + a').re by simpa using add_pos ha ha')
  field_simp
private lemma tendsto_unitIntervalIntegral_update_zero
    (i : ι) {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re) (ha'i : 0 < (a' - b i).re)
    (hz : z ∈ carlsonRVariableDomain) :
    Tendsto (fun w => carlsonRUnitIntervalIntegral a a' b (Function.update z i w))
      (𝓝[ {w : ℂ | 0 ≤ w.re}] 0)
      (𝓝 (carlsonRUnitIntervalIntegral a (a' - b i)
        (eraseCarlsonParameter i b) (eraseCarlsonVariable i z))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo 0 1)
  let P := fun u : ℝ => ∏ j : {j // j ≠ i},
    ((1 - u : ℂ) + (u : ℂ) * z j) ^ (-b j)
  have hbase (u : ℝ) (hu : u ∈ Set.Icc 0 1) (j : {j // j ≠ i}) :
      (1 - u : ℂ) + (u : ℂ) * z j ∈ slitPlane := by
    apply carlsonRightHalfPlane_subset_slitPlane
    have H : 0 < (z j).re := hz j
    change 0 < ((1 - u : ℂ) + (u : ℂ) * z j).re
    simp only [add_re, sub_re, one_re, ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
    by_cases hu0 : u = 0
    · simp [hu0]
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hu.2)
        (mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hu0)) H)
  have hP : ContinuousOn P (Set.Icc 0 1) := by
    apply continuousOn_finsetProd
    intro j hj
    have hc : Continuous (fun u : ℝ => (1 - u : ℂ) + (u : ℂ) * z j) := by fun_prop
    exact hc.continuousOn.cpow_const (fun u hu => hbase u hu j)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hP
  let E := Real.exp (Real.pi * |(b i).im|)
  let B := fun u : ℝ => ‖(u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - b i - 1)‖
  let W := fun u : ℝ => ‖(u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)‖
  let D : ℝ := 2 ^ (-(b i).re)
  let F := fun w : ℂ => fun u : ℝ =>
    (u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1) *
      (((1 - u : ℂ) + (u : ℂ) * w) ^ (-b i) * P u)
  have hFint : ∀ᶠ w in 𝓝[{w : ℂ | 0 ≤ w.re}] 0, AEStronglyMeasurable (F w) μ := by
    filter_upwards with w
    apply Measurable.aestronglyMeasurable
    dsimp [F, P]
    fun_prop
  have hbound : ∀ᶠ w in 𝓝[{w : ℂ | 0 ≤ w.re}] 0,
      ∀ᵐ u ∂μ, ‖F w u‖ ≤ (B u + W u * D) * (E * max C 0) := by
    have hwsmall : ∀ᶠ w : ℂ in 𝓝[{w : ℂ | 0 ≤ w.re}] 0, ‖w‖ < 1 := by
      have hm : ∀ᶠ w : ℂ in 𝓝 0, w ∈ Metric.ball 0 1 :=
        Metric.ball_mem_nhds (0 : ℂ) zero_lt_one
      simpa using hm.filter_mono
        (show 𝓝[{w : ℂ | 0 ≤ w.re}] 0 ≤ 𝓝 0 from inf_le_left)
    filter_upwards [self_mem_nhdsWithin, hwsmall] with w hw hsmall
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    have hu0 := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    let v : ℂ := (1 - u : ℂ) + (u : ℂ) * w
    have hvre : 1 - u ≤ v.re := by
      dsimp [v]
      simp only [ofReal_re, mul_re, ofReal_im, zero_mul, sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg hu0.le hw)
    have hvnorm : 1 - u ≤ ‖v‖ := hvre.trans (re_le_norm v)
    have hv : v ≠ 0 := ne_zero_of_re_pos (hu1.trans_le hvre)
    have hp : ‖v ^ (-b i)‖ ≤ ((1 - u) ^ (-(b i).re) + D) * E := by
      rw [norm_cpow_of_ne_zero hv, neg_re, neg_im, mul_neg, Real.exp_neg, div_inv_eq_mul]
      apply mul_le_mul
      · by_cases hbi : 0 ≤ (b i).re
        · exact (Real.rpow_le_rpow_of_nonpos hu1 hvnorm (neg_nonpos.mpr hbi)).trans
            (le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) _))
        · have hvle : ‖v‖ ≤ 2 := by
            calc
              ‖v‖ ≤ ‖(1 - u : ℂ)‖ + ‖(u : ℂ) * w‖ := norm_add_le _ _
              _ = (1 - u) + u * ‖w‖ := by
                rw [norm_mul, show (1 - u : ℂ) = ((1 - u : ℝ) : ℂ) by simp,
                  norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
                  abs_of_pos hu1, abs_of_pos hu0]
              _ ≤ 2 := by nlinarith [hu.1, hu.2]
          exact (Real.rpow_le_rpow (norm_nonneg _) hvle (by linarith)).trans
            (le_add_of_nonneg_left (Real.rpow_nonneg hu1.le _))
      · apply Real.exp_le_exp.mpr
        exact (le_abs_self (arg v * (b i).im)).trans (by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (abs_arg_le_pi v) (abs_nonneg _))
      · positivity
      · positivity
    have hbeta : ‖(u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)‖ *
        (1 - u) ^ (-(b i).re) = B u := by
      dsimp only [B]
      rw [norm_mul, norm_mul]
      have hone : (1 - u : ℂ) = ((1 - u : ℝ) : ℂ) := by simp
      simp only [hone, norm_cpow_eq_rpow_re_of_pos hu1, sub_re, one_re]
      rw [mul_assoc, ← Real.rpow_add hu1]
      congr 2
      ring
    calc
      ‖F w u‖ = ‖(u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)‖ *
          (‖v ^ (-b i)‖ * ‖P u‖) := by simp only [F, v, norm_mul]
      _ ≤ ‖(u : ℂ) ^ (a - 1) * (1 - u : ℂ) ^ (a' - 1)‖ *
          ((((1 - u) ^ (-(b i).re) + D) * E) * max C 0) := by
        gcongr
        exact (hC u ⟨hu.1.le, hu.2.le⟩).trans (le_max_left _ _)
      _ = _ := by
        change W u * ((((1 - u) ^ (-(b i).re) + D) * E) * max C 0) = _
        have hb' : W u * (1 - u) ^ (-(b i).re) = B u := hbeta
        rw [← mul_assoc, ← mul_assoc, mul_add, hb']
        ring
  have hBint : Integrable (fun u => (B u + W u * D) * (E * max C 0)) μ := by
    exact (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (betaIntegral_convergent ha ha'i).norm).add
      (((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        (betaIntegral_convergent ha ha').norm).mul_const D)).mul_const _
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun w => F w u) (𝓝[{w : ℂ | 0 ≤ w.re}] 0) (𝓝 (F 0 u)) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    have hslit : (1 - u : ℂ) + (u : ℂ) * 0 ∈ slitPlane := by
      apply carlsonRightHalfPlane_subset_slitPlane
      simpa [carlsonRightHalfPlane] using sub_pos.mpr hu.2
    have hc : ContinuousAt (fun w : ℂ => (1 - u : ℂ) + (u : ℂ) * w) 0 := by fun_prop
    have hpow := (continuousAt_cpow_const (b := -b i) hslit).comp_of_eq hc rfl
    have H : ContinuousAt (fun w : ℂ => F w u) 0 :=
      continuousAt_const.mul (hpow.mul continuousAt_const)
    exact H.tendsto.mono_left inf_le_left
  have H := tendsto_integral_filter_of_dominated_convergence _ hFint hbound hBint hlim
  have hfull (w : ℂ) : (∫ u, F w u ∂μ) =
      carlsonRUnitIntervalIntegral a a' b (Function.update z i w) := by
    apply integral_congr_ae
    filter_upwards with u
    dsimp only [F, carlsonRUnitIntervalIntegral, μ]
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [Function.update_self]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne j.property]
  have hzero : (∫ u, F 0 u ∂μ) = carlsonRUnitIntervalIntegral a (a' - b i)
      (eraseCarlsonParameter i b) (eraseCarlsonVariable i z) := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with u hu
    dsimp only [F, carlsonRUnitIntervalIntegral, eraseCarlsonParameter, eraseCarlsonVariable, P, μ]
    rw [mul_zero, add_zero]
    have hne : (1 - u : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr hu.2).ne'
    rw [← mul_assoc, mul_assoc ((u : ℂ) ^ (a - 1)), ← cpow_add _ _ hne]
    rw [show a' - 1 + -b i = a' - b i - 1 by ring]
  rw [hzero] at H
  simpa only [hfull] using H
end DirichletTransform
end CarlsonR
end
end

set_option autoImplicit true
@[expose] public section
open Complex Filter ProbabilityTheory MeasureTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    [Nontrivial ι] (i : ι) {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (ha'i : 0 < (a' - b i).re) (hsum : a + a' = ∑ j, b j)
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    Tendsto (fun w => regCarlsonRIntegral (-a) b (Function.update z i w))
      (𝓝[≠] 0 ⊓ 𝓟 (carlsonSmallVariableSector 1 1))
      (𝓝 (Gamma (a' - b i) / Gamma a' *
        regCarlsonRIntegral (-a) (eraseCarlsonParameter i b)
          (eraseCarlsonVariable i z))) := by
  let l := 𝓝[≠] (0 : ℂ) ⊓ 𝓟 (carlsonSmallVariableSector 1 1)
  have hwpos : ∀ᶠ w in l, 0 < w.re := by
    filter_upwards [(show {w : ℂ | w ≠ 0} ∈ l from
      mem_inf_of_left self_mem_nhdsWithin),
      (show carlsonSmallVariableSector 1 1 ∈ l from
      mem_inf_of_right (by simp))] with w hw hws
    apply (abs_arg_lt_pi_div_two_iff.mp (show |arg w| < Real.pi / 2 by
      rcases hws.2 with h | h
      · exact (hw h).elim
      · linarith)).resolve_right hw
  have hl : l ≤ 𝓝[{w : ℂ | 0 ≤ w.re}] 0 := by
    apply le_inf
    · exact inf_le_left.trans inf_le_left
    · exact le_principal_iff.mpr (hwpos.mono fun _ h => h.le)
  have H := (tendsto_unitIntervalIntegral_update_zero i ha ha' ha'i hz).mono_left hl
  have hs : a + (a' - b i) = ∑ j : {j // j ≠ i}, eraseCarlsonParameter i b j := by
    have H := Fintype.sum_eq_add_sum_subtype_ne b i
    rw [← hsum] at H
    dsimp only [eraseCarlsonParameter]
    linear_combination H
  have hb' : eraseCarlsonParameter i b ∈ mvBetaConvergent := fun j => hb j
  have hz' : eraseCarlsonVariable i z ∈ carlsonRVariableDomain := fun j => hz j
  rw [unitIntervalIntegral_eq_gamma_mul_reg ha ha'i hs hb' hz'] at H
  have hGa := Gamma_ne_zero_of_re_pos ha
  have hGa' := Gamma_ne_zero_of_re_pos ha'
  have H' := H.const_mul ((Gamma a * Gamma a')⁻¹)
  have heq : (fun w => (Gamma a * Gamma a')⁻¹ *
      carlsonRUnitIntervalIntegral a a' b (Function.update z i w)) =ᶠ[l]
      (fun w => regCarlsonRIntegral (-a) b (Function.update z i w)) := by
    filter_upwards [hwpos] with w hw
    have hzfull : Function.update z i w ∈ carlsonRVariableDomain := by
      intro j
      by_cases hji : j = i
      · subst j; simpa [carlsonRightHalfPlane] using hw
      · simpa [Function.update_of_ne hji] using hz j
    rw [unitIntervalIntegral_eq_gamma_mul_reg ha ha' hsum hb hzfull]
    field_simp
  have heqval : (Gamma a * Gamma a')⁻¹ *
      ((Gamma a * Gamma (a' - b i)) * regCarlsonRIntegral (-a)
        (eraseCarlsonParameter i b) (eraseCarlsonVariable i z)) =
      Gamma (a' - b i) / Gamma a' * regCarlsonRIntegral (-a)
        (eraseCarlsonParameter i b) (eraseCarlsonVariable i z) := by field_simp
  rw [heqval] at H'
  exact H'.congr' heq
end DirichletTransform
