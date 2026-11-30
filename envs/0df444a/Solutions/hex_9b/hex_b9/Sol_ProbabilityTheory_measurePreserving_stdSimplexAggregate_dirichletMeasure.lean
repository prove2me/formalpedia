-- Prove2me | solution 1 for ProbabilityTheory.measurePreserving_stdSimplexAggregate_dirichletMeasure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:03:35.992353+00:00
-- url     : https://prove2.me/submissions/b582834d-b2d5-47da-b0d6-a065e5defd59

module
public import Definitions.hex_6e.hex_35.Def_Dirichlet_Real_Moments
public import Mathlib.Probability.Moments.Variance
public import Definitions.hex_60.hex_a7.Def_Dirichlet_Real
public import Definitions.hex_23.hex_d8.Def_StdSimplexMeasure_MomentDetermination
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_b4.hex_ba.Def_Dirichlet_Real_Aggregation
public import Theorems.hex_6b.hex_a0.Thm_ProbabilityTheory_mem_mvRealBetaDomain_stdSimplexAggregate
public import Theorems.hex_2e.hex_f4.Thm_ProbabilityTheory_continuous_stdSimplexAggregate
public import Theorems.hex_61.hex_a6.Thm_ProbabilityTheory_integral_dirichletMeasure_comp_stdSimplexAggregate_monomial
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
public import Theorems.hex_be.hex_ad.Thm_MeasureTheory_Measure_stdSimplexMeasure_stdSimplex
public import Theorems.hex_de.hex_5c.Thm_ProbabilityTheory_dirichletMeasure_restrict
public import Theorems.hex_9d.hex_38.Thm_ProbabilityTheory_eq_of_forall_monomial_integral_eq_of_restrict_stdSimplex
public import Theorems.hex_28.hex_86.Thm_ProbabilityTheory_isProbabilityMeasure_dirichletMeasure
public import Theorems.hex_0f.hex_9d.Thm_continuous_stdSimplexAggregate
public import Theorems.hex_f4.hex_77.Thm_preimage_stdSimplexCoordMap
public import Theorems.hex_f0.hex_e2.Thm_preimage_stdSimplex_perm
public import Theorems.hex_20.hex_1d.Thm_stdSimplexAggregate_mem_stdSimplex
public import Theorems.hex_c8.hex_b4.Thm_stdSimplexCoordMap_mem_stdSimplex_iff
attribute [local fun_prop] Convexity.StdSimplex.continuous_map
attribute [local simp] Convexity.StdSimplex.coe_equivFreeCoords_symm_apply
attribute [local simp] Convexity.StdSimplex.coe_homeomorphFreeCoords_symm
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_empty
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ
attribute [local simp] Convexity.StdSimplex.coordinateMeasure_univ_unique
attribute [local simp] Convexity.StdSimplex.coordinates_homeomorphFreeCoords
attribute [local simp] Convexity.StdSimplex.coordinates_map
attribute [local simp] Convexity.StdSimplex.weights_equivFreeCoords_apply
attribute [local simp] Convexity.StdSimplex.weights_map_eq_stdSimplexAggregate
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
open scoped Classical
namespace ProbabilityTheory
theorem _root_.solution
    {κ : Type*} [Fintype κ] {f : ι → κ} (hf : Function.Surjective f)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    MeasurePreserving (stdSimplexAggregate f)
      (dirichletMeasure b) (dirichletMeasure (stdSimplexAggregate f b)) := by
  classical
  have hT : Continuous (stdSimplexAggregate (R := ℝ) f) :=
    continuous_stdSimplexAggregate f
  refine ⟨hT.measurable, ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl _ =>
      have : IsEmpty κ := ⟨fun k => (hf k).elim fun a _ => isEmptyElim a⟩
      unfold dirichletMeasure
      simp [stdSimplexMeasure_empty]
  | inr _ =>
      have : Nonempty κ := ⟨f (Classical.arbitrary ι)⟩
      have hb' : stdSimplexAggregate f b ∈ mvRealBetaDomain :=
        mem_mvRealBetaDomain_stdSimplexAggregate hf hb
      let : IsProbabilityMeasure (dirichletMeasure b) :=
        isProbabilityMeasure_dirichletMeasure hb
      let : IsProbabilityMeasure (dirichletMeasure (stdSimplexAggregate f b)) :=
        isProbabilityMeasure_dirichletMeasure hb'
      let : IsProbabilityMeasure
          (Measure.map (stdSimplexAggregate f) (dirichletMeasure b)) :=
        isProbabilityMeasure_map hT.aemeasurable
      refine eq_of_forall_monomial_integral_eq_of_restrict_stdSimplex ?_ ?_ ?_
      · refine Measure.restrict_eq_self_of_ae_mem ?_
        rw [ae_iff]
        change Measure.map (stdSimplexAggregate f) (dirichletMeasure b)
          (Convexity.StdSimplex.coordinateSet ℝ κ)ᶜ = 0
        rw [Measure.map_apply hT.measurable
          (Convexity.StdSimplex.isClosed_coordinateSet ℝ κ).measurableSet.compl]
        have hsub : Convexity.StdSimplex.coordinateSet ℝ ι ⊆ stdSimplexAggregate f ⁻¹' Convexity.StdSimplex.coordinateSet ℝ κ := by
          intro u hu
          exact stdSimplexAggregate_mem_stdSimplex hu
        refine measure_mono_null (fun u hu huι => hu (hsub huι)) ?_
        change dirichletMeasure b (Convexity.StdSimplex.coordinateSet ℝ ι)ᶜ = 0
        have hs := (Convexity.StdSimplex.isClosed_coordinateSet ℝ ι).measurableSet
        have h' := congrArg (fun η : Measure (ι → ℝ) => η (Convexity.StdSimplex.coordinateSet ℝ ι)ᶜ)
          (dirichletMeasure_restrict (ι := ι) b)
        rw [Measure.restrict_apply hs.compl] at h'
        simpa [Set.inter_compl_self] using h'.symm
      · exact dirichletMeasure_restrict _
      · intro m
        have hcont : Continuous (fun v : κ → ℝ => ∏ k, v k ^ m k) := by fun_prop
        rw [integral_map hT.aemeasurable hcont.aestronglyMeasurable]
        exact integral_dirichletMeasure_comp_stdSimplexAggregate_monomial hf hb m
end ProbabilityTheory
