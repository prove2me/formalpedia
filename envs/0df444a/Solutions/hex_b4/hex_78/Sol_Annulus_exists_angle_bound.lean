-- Prove2me | solution 1 for Annulus.exists_angle_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:26:42.441719+00:00
-- url     : https://prove2.me/submissions/5ae23440-f186-4ffa-856d-238ac1982cc5

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_78.hex_86.Thm_Annulus_Plank_ang_nonneg


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
variable {ι : Type*} [Fintype ι]
namespace Annulus
theorem _root_.solution (P : ι → Plank) :
    ∃ θ > 0, ∀ i j, (P i).ang (P j) ≠ 0 → θ ≤ (P i).ang (P j) := by
  classical
  set S : Finset ℝ := (Finset.univ.image fun q : ι × ι => (P q.1).ang (P q.2)).filter (· ≠ 0)
  by_cases hS : S.Nonempty
  · refine ⟨S.min' hS, ?_, fun i j hij => S.min'_le _ ?_⟩
    · have hm := S.min'_mem hS
      simp only [S, Finset.mem_filter, Finset.mem_image] at hm
      obtain ⟨⟨q, _, hq⟩, hne⟩ := hm
      rw [← hq] at hne ⊢
      exact lt_of_le_of_ne (Plank.ang_nonneg _ _) (Ne.symm hne)
    · simp only [S, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨(i, j), Finset.mem_univ _, rfl⟩, hij⟩
  · refine ⟨1, one_pos, fun i j hij => ?_⟩
    refine absurd ⟨(P i).ang (P j), ?_⟩ hS
    simp only [S, Finset.mem_filter, Finset.mem_image]
    exact ⟨⟨(i, j), Finset.mem_univ _, rfl⟩, hij⟩
end Annulus
