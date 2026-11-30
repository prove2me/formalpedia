-- Prove2me | solution 1 for DirichletTransform.carlsonPartialDeriv_carlsonRPolynomialNumerator_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:11:20.853404+00:00
-- url     : https://prove2.me/submissions/d185a051-a968-4366-9361-1570f2419882

module
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Definitions.hex_c1.hex_ae.Def_Carlson_RPolynomial_Differential
public import Theorems.hex_40.hex_bb.Thm_DirichletTransform_analyticOnNhd_carlsonRPolynomialNumerator_joint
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
public import Theorems.hex_47.hex_9b.Thm_DirichletTransform_addDirichletUnit_mem_mvBetaConvergent
public import Theorems.hex_86.hex_9a.Thm_DirichletTransform_analyticOnNhd_eq_of_eqOn_mvBetaConvergent
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_f0.hex_9c.Thm_DirichletTransform_carlsonEulerPoissonOperator_self
public import Theorems.hex_86.hex_81.Thm_DirichletTransform_carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_42.hex_da.Thm_DirichletTransform_dirichletConvergenceRegion_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_d9.hex_00.Thm_DirichletTransform_regCarlsonDirichletAverage_const_mul
public import Theorems.hex_94.hex_cc.Thm_DirichletTransform_regCarlsonDirichletAverage_pow
public import Theorems.hex_16.hex_74.Thm_DirichletTransform_regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma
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
open Complex Finset ProbabilityTheory
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform
variable {ι : Type*} [Fintype ι]
private theorem analyticOnNhd_partial_carlsonRPolynomialNumerator
    (n : ℕ) (i : ι) (z : ι → ℂ) :
    AnalyticOnNhd ℂ (fun b => carlsonPartialDeriv i
      (carlsonRPolynomialNumerator n b) z) Set.univ := by
  let F := fun p : (ι → ℂ) × (ι → ℂ) => carlsonRPolynomialNumerator n p.1 p.2
  have hF : AnalyticOnNhd ℂ F Set.univ := analyticOnNhd_carlsonRPolynomialNumerator_joint n
  have heq (b : ι → ℂ) : carlsonPartialDeriv i (carlsonRPolynomialNumerator n b) z =
      fderiv ℂ F (b, z) (0, Pi.single i 1) := by
    have hd : HasFDerivAt F (fderiv ℂ F (b, z)) (b, Function.update z i (z i)) := by
      simpa using (hF (b, z) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    exact (hd.comp_hasDerivAt (z i)
      ((hasDerivAt_const (z i) b).prodMk (hasDerivAt_update z i (z i)))).deriv
  simp_rw [heq]
  intro b _
  have hmap : AnalyticAt ℂ (fun b : ι → ℂ => (b, z)) b :=
    analyticAt_id.prod analyticAt_const
  exact ((ContinuousLinearMap.apply ℂ ℂ (0, Pi.single i 1)).analyticAt _).comp
    (((hF _ (Set.mem_univ _)).fderiv).comp hmap)
end DirichletTransform
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex Finset ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (n : ℕ) (i : ι) (b z : ι → ℂ) :
    carlsonPartialDeriv i (carlsonRPolynomialNumerator (n + 1) b) z =
      (n + 1 : ℂ) * b i * carlsonRPolynomialNumerator n (addDirichletUnit b i) z := by
  have hright : AnalyticOnNhd ℂ (fun b =>
      (n + 1 : ℂ) * b i * carlsonRPolynomialNumerator n (addDirichletUnit b i) z) Set.univ := by
    intro b _
    apply (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt b)).mul
    have hmap : AnalyticAt ℂ (fun b => (addDirichletUnit b i, z)) b := by
      apply AnalyticAt.prod _ analyticAt_const
      apply AnalyticAt.pi
      intro j
      by_cases hji : j = i
      · subst j
        simpa [addDirichletUnit] using!
          ((ContinuousLinearMap.proj (R := ℂ) i).analyticAt b).add analyticAt_const
      · simpa [addDirichletUnit, hji] using!
          (ContinuousLinearMap.proj (R := ℂ) j).analyticAt b
    have H := (analyticOnNhd_carlsonRPolynomialNumerator_joint n
      (addDirichletUnit b i, z) (Set.mem_univ _)).comp_of_eq hmap rfl
    simpa only using! H
  have heq := analyticOnNhd_eq_of_eqOn_mvBetaConvergent
    (analyticOnNhd_partial_carlsonRPolynomialNumerator (n + 1) i z) hright (by
      intro b hb
      dsimp only
      let : Nonempty ι := ⟨i⟩
      have hS : 0 < (∑ j, b j).re := by
        change 0 < Complex.reCLM (∑ j, b j)
        rw [map_sum]
        exact sum_pos (fun j _ => hb j) univ_nonempty
      have hG : Gamma ((∑ j, b j) + (n + 1 : ℕ)) ≠ 0 :=
        Gamma_ne_zero_of_re_pos (by simp only [add_re, natCast_re]; positivity)
      have hnum (w : ι → ℂ) : carlsonRPolynomialNumerator (n + 1) b w =
          Gamma ((∑ j, b j) + (n + 1 : ℕ)) * regCarlsonR (n + 1) w b := by
        rw [regCarlsonR, regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma]
        field_simp
      have hfun : carlsonRPolynomialNumerator (n + 1) b = fun w =>
          Gamma ((∑ j, b j) + (n + 1 : ℕ)) *
            regCarlsonDirichletAverage b w (fun x => x ^ (n + 1)) := by
        funext w
        rw [hnum, regCarlsonDirichletAverage_pow _ _ hb]
      rw [hfun, carlsonPartialDeriv, deriv_const_mul_field]
      change Gamma _ * carlsonPartialDeriv i
        (fun w => regCarlsonDirichletAverage b w (fun x => x ^ (n + 1))) z = _
      have hpoly : AnalyticOnNhd ℂ (fun x : ℂ => x ^ (n + 1)) Set.univ := by
        simpa only [Pi.pow_apply, id_eq] using! (analyticOnNhd_id (𝕜 := ℂ)).pow (n + 1)
      rw [carlsonPartialDeriv_regCarlsonDirichletAverage_of_analyticOnNhd isOpen_univ
        (convex_univ : Convex ℝ (Set.univ : Set ℂ)) hpoly
        hb (Set.subset_univ _) i]
      have hdp : deriv (fun x : ℂ => x ^ (n + 1)) = fun x => (n + 1 : ℂ) * x ^ n := by
        funext x
        simp
      rw [hdp]
      rw [regCarlsonDirichletAverage_const_mul,
        regCarlsonDirichletAverage_pow _ _ (addDirichletUnit_mem_mvBetaConvergent hb i),
        regCarlsonR, regCarlsonRPolynomial_eq_numerator_mul_one_div_Gamma]
      have hs : (∑ j, addDirichletUnit b i j) + n = (∑ j, b j) + (n + 1 : ℕ) := by
        simp only [addDirichletUnit, sum_update_of_mem (mem_univ i), Nat.cast_add, Nat.cast_one]
        have H := sum_erase_add univ b (mem_univ i)
        simp only [sdiff_singleton_eq_erase] at *
        rw [← H]
        ring
      rw [hs]
      field_simp)
  exact congrFun heq b
end DirichletTransform
