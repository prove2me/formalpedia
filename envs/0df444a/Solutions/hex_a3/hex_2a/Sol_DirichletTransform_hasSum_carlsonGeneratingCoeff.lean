-- Prove2me | solution 1 for DirichletTransform.hasSum_carlsonGeneratingCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:31:00.46725+00:00
-- url     : https://prove2.me/submissions/0771bb90-3a9d-4bf2-a893-4c2810532a1a

module
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f2.hex_d4.Def_Carlson_RPolynomial_Generating
public import Theorems.hex_3d.hex_d5.Thm_DirichletTransform_carlsonGeneratingCoeff_cons
public import Theorems.hex_60.hex_58.Thm_DirichletTransform_carlsonGeneratingCoeff_empty
public import Theorems.hex_ec.hex_d7.Thm_Complex_hasSum_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_94.hex_f6.Thm_Complex_summable_norm_ascPochhammer_mul_pow_div_factorial
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_af.hex_d3.Thm_DirichletTransform_carlsonAffineForm_perm
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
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
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Complex Filter Finset
open scoped Classical Topology Nat
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (s : Finset ι) (b z : ι → ℂ) (t : ℂ)
    (ht : ∀ i ∈ s, ‖t * z i‖ < 1) :
    HasSum (fun n : ℕ =>
      carlsonGeneratingCoeff s b z n / (n.factorial : ℂ) * t ^ n)
      (∏ i ∈ s, 1 / (1 - t * z i) ^ (b i)) ∧
    Summable (fun n : ℕ =>
      ‖carlsonGeneratingCoeff s b z n / (n.factorial : ℂ) * t ^ n‖) := by
  induction s using Finset.cons_induction with
  | empty =>
      have hterm : ∀ n : ℕ,
          carlsonGeneratingCoeff (∅ : Finset ι) b z n / (n.factorial : ℂ) * t ^ n =
            if n = 0 then 1 else 0 := by
        intro n
        rw [carlsonGeneratingCoeff_empty]
        split_ifs with hn
        · subst n; simp
        · simp
      constructor
      · convert hasSum_ite_eq (0 : ℕ) (1 : ℂ)
        · exact hterm _
        · simp
      · have hnorm : ∀ n : ℕ,
            ‖carlsonGeneratingCoeff (∅ : Finset ι) b z n / (n.factorial : ℂ) * t ^ n‖ =
              if n = 0 then (1 : ℝ) else 0 := by
          intro n
          rw [hterm]
          split_ifs <;> simp
        convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).summable
        exact hnorm _
  | cons i s hi ih =>
      have ih' := ih (fun j hj => ht j (mem_cons.mpr (Or.inr hj)))
      have hti : ‖t * z i‖ < 1 := ht i (by simp)
      have hf := hasSum_ascPochhammer_mul_pow_div_factorial (b i) (t * z i) hti
      have hfnorm :=
        summable_norm_ascPochhammer_mul_pow_div_factorial (b i) (t * z i) hti
      let f : ℕ → ℂ := fun k =>
        (ascPochhammer ℂ k).eval (b i) / (k.factorial : ℂ) * (t * z i) ^ k
      let g : ℕ → ℂ := fun l =>
        carlsonGeneratingCoeff s b z l / (l.factorial : ℂ) * t ^ l
      have hCauchy :=
        hasSum_sum_range_mul_of_summable_norm (R := ℂ) (f := f) (g := g)
          hfnorm ih'.2
      have hident := carlsonGeneratingCoeff_cons (s := s) (i := i) hi b z t
      have hfun :
          (fun n : ℕ => ∑ k ∈ range (n + 1), f k * g (n - k)) =
            fun n =>
              carlsonGeneratingCoeff (cons i s hi) b z n / (n.factorial : ℂ) * t ^ n := by
        funext n
        exact (hident n).symm
      constructor
      · rw [hfun] at hCauchy
        rw [hf.tsum_eq, ih'.1.tsum_eq] at hCauchy
        simp only [one_div, prod_cons] at hCauchy ⊢
        simpa [mul_inv] using hCauchy
      · have hnormCauchy :=
          summable_norm_sum_mul_range_of_summable_norm (R := ℂ) hfnorm ih'.2
        have hfun' :
            (fun n : ℕ => ‖∑ k ∈ range (n + 1), f k * g (n - k)‖) =
              fun n =>
                ‖carlsonGeneratingCoeff (cons i s hi) b z n / (n.factorial : ℂ) *
                  t ^ n‖ := by
          funext n
          rw [hident n]
        rwa [hfun'] at hnormCauchy
end DirichletTransform
