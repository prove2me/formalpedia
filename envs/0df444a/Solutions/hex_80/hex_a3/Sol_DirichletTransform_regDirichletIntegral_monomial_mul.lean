-- Prove2me | solution 1 for DirichletTransform.regDirichletIntegral_monomial_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:25:28.572291+00:00
-- url     : https://prove2.me/submissions/d6b9651b-bb5b-4b5c-926d-40b8711f6af8

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Analytic.Polynomial
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Theorems.hex_df.hex_3d.Thm_DirichletTransform_regDirichletMonomialTransform_zero
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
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
attribute [local simp] MeasurableEquiv.piFinSnoc_apply
attribute [local simp] MeasurableEquiv.piFinSnoc_symm_apply
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff


attribute [local simp] DirichletTransform.regDirichletMonomialTransform_zero

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) (m : ι → ℕ) (f : (ι → ℝ) → ℂ) :
    regDirichletIntegral b (fun u ↦ (∏ i, (u i : ℂ) ^ m i) * f u) =
      mvPochhammer b m * regDirichletIntegral (fun i ↦ b i + m i) f := by
  classical
  by_cases hι : Nonempty ι
  swap
  · let _ : IsEmpty ι := not_nonempty_iff.mp hι
    simp [regDirichletIntegral, MeasureTheory.Measure.stdSimplexMeasure_empty]
  let _ := hι
  let b' : ι → ℂ := fun i ↦ b i + m i
  have hbpos (i : ι) : 0 < (b i).re := by
    simpa [mvBetaConvergent] using hb i
  have hb' : b' ∈ mvBetaConvergent := by
    intro i
    dsimp [b']
    simpa only [add_re, ofReal_natCast] using
      add_pos_of_pos_of_nonneg (hbpos i) (Nat.cast_nonneg (m i))
  have hgamma (i : ι) :
      Gamma (b' i) = (ascPochhammer ℂ (m i)).eval (b i) * Gamma (b i) := by
    dsimp [b']
    apply (div_eq_iff (Gamma_ne_zero_of_re_pos (hbpos i))).mp
    exact Gamma_add_nat_div_Gamma_eq (b i) (fun k h ↦ by
      have hi := hbpos i
      rw [h] at hi
      simp only [neg_re] at hi
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) hi)
  have hpoch (i : ι) : (ascPochhammer ℂ (m i)).eval (b i) ≠ 0 := by
    intro hzero
    have hgzero : Gamma (b' i) = 0 := by rw [hgamma, hzero, zero_mul]
    exact (Gamma_ne_zero_of_re_pos (hb' i)) hgzero
  have hae := MeasureTheory.Measure.ae_zero_lt_of_mem_stdSimplex (ι := ι)
  have hfun :
      (fun u : ι → ℝ ↦ regDirichletDensity b u * ∏ i, (u i : ℂ) ^ m i)
        =ᵐ[(MeasureTheory.Measure.stdSimplexMeasure (ι := ι)).restrict (Convexity.StdSimplex.coordinateSet ℝ ι)]
      fun u ↦ mvPochhammer b m * regDirichletDensity b' u := by
    have hmem := self_mem_ae_restrict
      (μ := MeasureTheory.Measure.stdSimplexMeasure) (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
    filter_upwards [hmem, hae] with u hu hupos
    have hinter : u ∈ stdSimplexInterior := ⟨hu, hupos⟩
    rw [regDirichletDensity, regDirichletDensity,
      Set.indicator_of_mem hinter, Set.indicator_of_mem hinter]
    unfold mvPochhammer
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [hgamma]
    have hu0 : (u i : ℂ) ≠ 0 := ofReal_ne_zero.mpr (hupos i).ne'
    rw [show b' i - 1 = (b i - 1) + m i by simp [b']; ring,
      cpow_add _ _ hu0]
    rw [cpow_natCast]
    field_simp [hpoch i]
  unfold regDirichletIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hfun] with u hu
  simpa only [mul_assoc] using congrArg (· * f u) hu
end DirichletTransform
