-- Prove2me | solution 1 for ProbabilityTheory.mem_stdSimplexInterior_perm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:24:14.827635+00:00
-- url     : https://prove2.me/submissions/4be64550-42d7-486d-a761-a2d6cabefc1a

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
public import Theorems.hex_b5.hex_85.Thm_Convexity_StdSimplex_coe_equivFreeCoords_symm_apply
public import Theorems.hex_f4.hex_fa.Thm_Convexity_StdSimplex_coe_homeomorphFreeCoords_symm
public import Theorems.hex_5a.hex_82.Thm_Convexity_StdSimplex_coordinateMeasure_empty
public import Theorems.hex_ca.hex_be.Thm_Convexity_StdSimplex_coordinateMeasure_univ
public import Theorems.hex_68.hex_2c.Thm_Convexity_StdSimplex_coordinateMeasure_univ_unique
public import Theorems.hex_d5.hex_6d.Thm_Convexity_StdSimplex_coordinates_homeomorphFreeCoords
public import Theorems.hex_5d.hex_19.Thm_Convexity_StdSimplex_coordinates_map
public import Theorems.hex_4b.hex_82.Thm_Convexity_StdSimplex_weights_equivFreeCoords_apply
public import Theorems.hex_fc.hex_6b.Thm_Convexity_StdSimplex_weights_map_eq_stdSimplexAggregate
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
attribute [local simp] MeasureTheory.Measure.stdSimplexMeasure_stdSimplex
attribute [local simp] preimage_stdSimplexCoordMap
attribute [local simp] preimage_stdSimplex_perm
attribute [local simp] stdSimplexCoordMap_mem_stdSimplex_iff



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]
namespace ProbabilityTheory
theorem _root_.solution (σ : Equiv.Perm ι) (u : ι → ℝ) :
    (u ∘ σ) ∈ stdSimplexInterior ↔ u ∈ stdSimplexInterior := by
  have hsimp : (u ∘ σ) ∈ Convexity.StdSimplex.coordinateSet ℝ ι ↔ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι := by
    change u ∈ (fun v ↦ v ∘ σ) ⁻¹' Convexity.StdSimplex.coordinateSet ℝ ι ↔ _
    rw [preimage_stdSimplex_perm]
  constructor
  · rintro ⟨hu, hp⟩
    exact ⟨hsimp.mp hu, fun i ↦ by simpa using hp (σ.symm i)⟩
  · rintro ⟨hu, hp⟩
    exact ⟨hsimp.mpr hu, fun i ↦ hp (σ i)⟩
end ProbabilityTheory
