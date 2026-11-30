-- Prove2me | solution 1 for ProbabilityTheory.integrableOn_regDirichletDensity_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:31:50.249232+00:00
-- url     : https://prove2.me/submissions/3c497fe1-c377-4dcf-959a-3e1032a55412

module
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Theorems.hex_89.hex_b8.Thm_ProbabilityTheory_measurable_regDirichletDensity
public import Theorems.hex_8c.hex_f8.Thm_Complex_integrableOn_mvBetaMonomial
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



set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent)
    {f : (ι → ℝ) → ℂ}
    (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    IntegrableOn
      (fun u => regDirichletDensity b u * f u)
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      rw [stdSimplexMeasure_empty]
      simpa [IntegrableOn] using
        (integrable_zero_measure (f := fun u => regDirichletDensity b u * f u))
  | inr hι =>
    let _ := hι
    let K := Convexity.StdSimplex.coordinateSet ℝ ι
    obtain ⟨C, hC⟩ := bddAbove_def.mp
      ((Convexity.StdSimplex.isCompact_coordinateSet ℝ ι).bddAbove_image hf.norm)
    have hf_le : ∀ u ∈ K, ‖f u‖ ≤ max C 0 := by
      intro u hu
      exact (hC _ ⟨u, hu, rfl⟩).trans (le_max_left _ _)
    have hmono := Complex.integrableOn_mvBetaMonomial b hb
    have hgamma : IntegrableOn
        (fun u : ι → ℝ ↦ (max C 0 / ∏ i, ‖Gamma (b i)‖) *
          ‖∏ i, (u i : ℂ) ^ (b i - 1)‖) K stdSimplexMeasure :=
      hmono.norm.const_mul _
    apply Integrable.mono hgamma
    · exact (measurable_regDirichletDensity b).aestronglyMeasurable.mul
        (hf.aestronglyMeasurable (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet)
    · filter_upwards [self_mem_ae_restrict (μ := stdSimplexMeasure)
          (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet,
          ae_zero_lt_of_mem_stdSimplex (ι := ι)] with u hu hupos
      have hinter : u ∈ stdSimplexInterior := ⟨hu, hupos⟩
      simp only [regDirichletDensity, Set.indicator_of_mem hinter, norm_mul, norm_prod,
        norm_div]
      have hden_pos : 0 < ∏ i, ‖Gamma (b i)‖ := Finset.prod_pos fun i _ ↦
        norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (hb i))
      simp only [Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0),
        abs_of_nonneg (norm_nonneg _)]
      calc
        (∏ i, ‖(u i : ℂ) ^ (b i - 1)‖ / ‖Gamma (b i)‖) * ‖f u‖ =
            ‖f u‖ / (∏ i, ‖Gamma (b i)‖) *
              ∏ i, ‖(u i : ℂ) ^ (b i - 1)‖ := by
          rw [Finset.prod_div_distrib]
          field_simp
        _ ≤ (max C 0 / ∏ i, ‖Gamma (b i)‖) *
              ∏ i, ‖(u i : ℂ) ^ (b i - 1)‖ := by
          gcongr
          exact hf_le u hu
end ProbabilityTheory
