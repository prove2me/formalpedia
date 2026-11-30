-- Prove2me | solution 1 for Complex.integrableOn_mvBetaMonomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:19:49.610966+00:00
-- url     : https://prove2.me/submissions/ff678f4d-7dcb-4e3c-a562-58618d96309d

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
public import Theorems.hex_21.hex_1b.Thm_MeasurableEquiv_piFinSnoc_apply
public import Theorems.hex_ca.hex_45.Thm_MeasurableEquiv_piFinSnoc_symm_apply
public import Theorems.hex_a2.hex_fb.Thm_MeasureTheory_Measure_ae_zero_lt_of_mem_stdSimplex
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_47.hex_7f.Thm_ProbabilityTheory_integrableOn_mvRealBetaMonomial
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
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
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]
namespace Complex
theorem _root_.solution
    (b : ι → ℂ) (hb : b ∈ mvBetaConvergent) :
    IntegrableOn (fun u : ι → ℝ ↦ ∏ i, (u i : ℂ) ^ (b i - 1))
      (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl hι =>
      let _ := hι
      simp [stdSimplexMeasure_empty]
  | inr hι =>
      let _ := hι
      let a : ι → ℝ := fun i ↦ (b i).re
      have ha : a ∈ ProbabilityTheory.mvRealBetaDomain := fun i => hb i
      have hreal : IntegrableOn (fun u : ι → ℝ ↦ ∏ i, u i ^ (a i - 1))
          (Convexity.StdSimplex.coordinateSet ℝ ι) stdSimplexMeasure :=
        ProbabilityTheory.integrableOn_mvRealBetaMonomial ha
      let P : Set (ι → ℝ) := {u | ∀ i, 0 < u i}
      have hPopen : IsOpen P := by
        rw [show P = ⋂ i, {u : ι → ℝ | 0 < u i} by ext u; simp [P]]
        exact isOpen_iInter_of_finite fun i ↦
          isOpen_lt continuous_const (continuous_apply i)
      have hrealP := hreal.mono_set (Set.inter_subset_left :
        Convexity.StdSimplex.coordinateSet ℝ ι ∩ P ⊆ Convexity.StdSimplex.coordinateSet ℝ ι)
      have hcomplexP : IntegrableOn (fun u : ι → ℝ ↦ ∏ i, (u i : ℂ) ^ (b i - 1))
          (Convexity.StdSimplex.coordinateSet ℝ ι ∩ P) stdSimplexMeasure := by
        apply Integrable.mono hrealP
        · apply ContinuousOn.aestronglyMeasurable
          · apply continuousOn_finsetProd
            intro i _
            exact (Complex.continuous_ofReal.comp (continuous_apply i)).continuousOn.cpow_const
              (fun _ hu ↦ ofReal_mem_slitPlane.2 (hu.2 i))
          · exact (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet.inter hPopen.measurableSet
        · filter_upwards [self_mem_ae_restrict (μ := stdSimplexMeasure)
              ((Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet.inter hPopen.measurableSet)] with u hu
          simp only [Set.mem_inter_iff] at hu
          simp only [norm_prod]
          apply le_of_eq
          apply Finset.prod_congr rfl
          intro i _
          rw [norm_cpow_eq_rpow_re_of_pos (hu.2 i)]
          simp [a, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hu.2 i) _)]
      apply hcomplexP.congr_set_ae
      have hae : ∀ᵐ u ∂stdSimplexMeasure,
          u ∈ Convexity.StdSimplex.coordinateSet ℝ ι → ∀ i, 0 < u i :=
        (ae_restrict_iff' (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet).mp
          (ae_zero_lt_of_mem_stdSimplex (ι := ι))
      filter_upwards [hae] with u hu
      apply propext
      constructor
      · intro hus
        exact ⟨hus, hu hus⟩
      · exact fun hus ↦ hus.1
end Complex
