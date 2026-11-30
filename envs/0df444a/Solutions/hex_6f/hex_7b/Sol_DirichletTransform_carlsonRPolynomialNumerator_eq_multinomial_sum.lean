-- Prove2me | solution 1 for DirichletTransform.carlsonRPolynomialNumerator_eq_multinomial_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:17:54.542048+00:00
-- url     : https://prove2.me/submissions/59a3b5ad-8797-4731-a9cf-c14a6f024d70

module
public import Definitions.hex_30.hex_13.Def_Carlson_RPolynomial_Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Definitions.hex_01.hex_04.Def_Carlson_RPolynomial_Coefficients
public import Theorems.hex_c3.hex_5c.Thm_DirichletTransform_coeff_carlsonPowerPolynomial
public import Theorems.hex_dc.hex_b8.Thm_DirichletTransform_coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne
public import Theorems.hex_56.hex_15.Thm_DirichletTransform_carlsonRPolynomialNumerator_zero
public import Theorems.hex_2c.hex_f3.Thm_DirichletTransform_carlsonPowerPolynomial_zero
public import Theorems.hex_6d.hex_45.Thm_DirichletTransform_carlsonPowerPolynomial_one
public import Theorems.hex_e5.hex_05.Thm_DirichletTransform_regCarlsonRPolynomial_zero
public import Theorems.hex_95.hex_ff.Thm_DirichletTransform_regCarlsonRPolynomial_zero_variables
public import Theorems.hex_0a.hex_b2.Thm_DirichletTransform_map_equivFunOnFinite_piAntidiag_univ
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
public import Theorems.hex_aa.hex_28.Thm_DirichletTransform_eval_carlsonAffinePolynomial
public import Theorems.hex_5d.hex_55.Thm_DirichletTransform_eval_carlsonPowerPolynomial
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
attribute [local simp] DirichletTransform.eval_carlsonAffinePolynomial
attribute [local simp] DirichletTransform.eval_carlsonPowerPolynomial
attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.carlsonRPolynomialNumerator_zero
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_zero
attribute [local simp] DirichletTransform.carlsonPowerPolynomial_one
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero
attribute [local simp] DirichletTransform.regCarlsonRPolynomial_zero_variables

set_option autoImplicit true
@[expose] public section
open Complex Finset
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (n : ℕ) (b z : ι → ℂ) :
    carlsonRPolynomialNumerator n b z =
      ∑ m ∈ piAntidiag (univ : Finset ι) n,
        (Nat.multinomial univ m : ℂ) * (∏ i, z i ^ m i) *
          ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by
  unfold carlsonRPolynomialNumerator
  have hsub : (carlsonPowerPolynomial n z).support ⊆
      finsuppAntidiag (univ : Finset ι) n := by
    intro m hm
    have hdeg : m.sum (fun _ e ↦ e) = n := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm)
        (coeff_carlsonPowerPolynomial_eq_zero_of_sum_ne n z m hne)
    refine (mem_finsuppAntidiag (s := univ) (n := n) (f := m)).2 ⟨?_, subset_univ _⟩
    have : univ.sum (m : ι → ℕ) = m.sum (fun _ e ↦ e) := by
      simpa using
        (Finsupp.sum_of_support_subset m (subset_univ m.support)
          (fun _ e ↦ e) (fun _ _ ↦ rfl)).symm
    exact this.trans hdeg
  have hsum :
      ∑ m ∈ (carlsonPowerPolynomial n z).support,
          (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
            ∏ i, (ascPochhammer ℂ (m i)).eval (b i) =
        ∑ m ∈ finsuppAntidiag (univ : Finset ι) n,
          (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) *
            ∏ i, (ascPochhammer ℂ (m i)).eval (b i) := by
    apply Finset.sum_subset hsub
    intro m hm hn
    have hdeg : univ.sum (m : ι → ℕ) = n :=
      (mem_finsuppAntidiag.mp hm).1
    have hcoeff := coeff_carlsonPowerPolynomial n z m
    have hz : (carlsonPowerPolynomial n z).coeff m = 0 :=
      MvPolynomial.notMem_support_iff.mp hn
    have hsum' : m.sum (fun _ e ↦ e) = n := by
      have : univ.sum (m : ι → ℕ) = m.sum (fun _ e ↦ e) := by
        simpa using
          (Finsupp.sum_of_support_subset m (subset_univ m.support)
            (fun _ e ↦ e) (fun _ _ ↦ rfl)).symm
      exact this.symm.trans hdeg
    simp only [hsum', ↓reduceIte] at hcoeff
    have : (m.multinomial : ℂ) * m.prod (fun i e ↦ z i ^ e) = 0 :=
      hcoeff ▸ hz
    rw [this, zero_mul]
  rw [hsum, ← map_equivFunOnFinite_piAntidiag_univ, sum_map]
  apply sum_congr rfl
  intro f hf
  simp only [Function.Embedding.coeFn_mk]
  have hsupp : (Finsupp.equivFunOnFinite.symm f).support ⊆ univ := subset_univ _
  rw [Finsupp.multinomial_eq_of_support_subset hsupp]
  have hprod :
      (Finsupp.equivFunOnFinite.symm f).prod (fun i e ↦ z i ^ e) =
        ∏ i, z i ^ f i := by
    rw [Finsupp.prod_of_support_subset _ hsupp (fun i e ↦ z i ^ e) (by simp)]
    simp
  simp [hprod]
end DirichletTransform
