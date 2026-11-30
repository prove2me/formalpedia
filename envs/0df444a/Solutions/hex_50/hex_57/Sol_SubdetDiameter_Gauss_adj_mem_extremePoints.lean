-- Prove2me | solution 1 for SubdetDiameter.Gauss.adj_mem_extremePoints
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:49.432557+00:00
-- url     : https://prove2.me/submissions/fc69fc34-76ae-4661-a00e-6de50112a2c9

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_adj_mem_extremePoints
theorem left_extreme {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (u v : E)
    (huv : u ≠ v) (h : IsExtreme ℝ P (segment ℝ u v)) : u ∈ Set.extremePoints ℝ P := by
  refine ⟨h.subset (left_mem_segment ℝ u v), fun x₁ hx₁ x₂ hx₂ hx => ?_⟩
  have h1 : x₁ ∈ segment ℝ u v := h.left_mem_of_mem_openSegment hx₁ hx₂
    (left_mem_segment ℝ u v) hx
  have h2 : x₂ ∈ segment ℝ u v := h.right_mem_of_mem_openSegment hx₁ hx₂
    (left_mem_segment ℝ u v) hx
  rw [segment_eq_image'] at h1 h2
  obtain ⟨t₁, ⟨ht₁0, ht₁1⟩, rfl⟩ := h1
  obtain ⟨t₂, ⟨ht₂0, ht₂1⟩, rfl⟩ := h2
  obtain ⟨a, b, ha, hb, hab, he⟩ := hx
  have key : (a * t₁ + b * t₂) • (v - u) = 0 := by
    have : a • (u + t₁ • (v - u)) + b • (u + t₂ • (v - u)) - u =
        (a * t₁ + b * t₂) • (v - u) + (a + b - 1) • u := by module
    rw [hab, sub_self, zero_smul, add_zero, he, sub_self] at this
    exact this.symm
  rcases smul_eq_zero.1 key with hk | hk
  · have : t₁ = 0 := by nlinarith [mul_nonneg ha.le ht₁0, mul_nonneg hb.le ht₂0]
    simp [this]
  · exact absurd (sub_eq_zero.1 hk).symm huv
end SubdetDiameter.Gauss.Aux_adj_mem_extremePoints
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] (P : Set E) (u v : E)
    (h : Hirsch.Adj P u v) :
    u ∈ Set.extremePoints ℝ P ∧ v ∈ Set.extremePoints ℝ P := by
  obtain ⟨huv, hext⟩ := h
  refine ⟨SubdetDiameter.Gauss.Aux_adj_mem_extremePoints.left_extreme P u v huv hext,
    SubdetDiameter.Gauss.Aux_adj_mem_extremePoints.left_extreme P v u (Ne.symm huv) ?_⟩
  rwa [segment_symm]
