-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P92.cyclicity_criteria
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:20:05.65596+00:00
-- url     : https://prove2.me/submissions/ca5571cc-e429-4c16-a2d9-d6d88f22e53e

import Definitions.hex_8e.hex_89.Def_QAlgorithms_Papers_Independent_Intakethird100_P92

noncomputable section

open QAlgorithms.Papers.Independent.Intakethird100
open P92

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

-- The source includes both the section instance and the named theorem instance.
theorem solution [CompleteSpace E] [hHilbert : CompleteSpace E]
    (U : RealUnitaryAction (E := E)) (F : Submodule ℂ E)
    (hF : ∀ t : ℝ, 0 < t → ∀ x ∈ F, U.op t x ∈ F) :
    ((orbitSpan U F (Set.Iio 0)).topologicalClosure = ⊤ ↔
      ∃ D : Submodule ℂ E, Dense (D : Set E) ∧
        ∀ v : D, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → U.op t v ∈ F) ∧
    ((∃ D : Submodule ℂ E, Dense (D : Set E) ∧
        ∀ v : D, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → U.op t v ∈ F) ↔ P92.IsCyclic U F) := by
  have criterion (S : Set ℝ) (hS : Set.Iio 0 ⊆ S) :
      (orbitSpan U F S).topologicalClosure = ⊤ ↔
        ∃ D : Submodule ℂ E, Dense (D : Set E) ∧
          ∀ v : D, ∃ T : ℝ, ∀ t : ℝ, T ≤ t → U.op t v ∈ F := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    constructor
    · intro hd
      refine ⟨orbitSpan U F S, hd, ?_⟩
      rintro ⟨x, hx⟩
      change ∃ T : ℝ, ∀ t : ℝ, T ≤ t → U.op t x ∈ F
      unfold orbitSpan at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨s, _, y, hy, rfl⟩ := hx
        refine ⟨1 - s, fun t ht => ?_⟩
        rw [← U.add]
        exact hF _ (lt_of_lt_of_le zero_lt_one (sub_le_iff_le_add.mp ht)) y hy
      | zero =>
        refine ⟨0, fun t _ => ?_⟩
        rw [map_zero]
        exact F.zero_mem
      | add x y _ _ ihx ihy =>
        obtain ⟨a, ha⟩ := ihx
        obtain ⟨b, hb⟩ := ihy
        refine ⟨max a b, fun t ht => ?_⟩
        rw [map_add]
        exact F.add_mem (ha t ((le_max_left _ _).trans ht)) (hb t ((le_max_right _ _).trans ht))
      | smul c x _ ih =>
        obtain ⟨a, ha⟩ := ih
        refine ⟨a, fun t ht => ?_⟩
        rw [map_smul]
        exact F.smul_mem c (ha t ht)
    · rintro ⟨D, hd, hD⟩
      apply hd.mono
      intro x hx
      obtain ⟨T, hT⟩ := hD ⟨x, hx⟩
      let s := max T 1
      have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      apply Submodule.subset_span
      refine ⟨-s, hS (Set.mem_Iio.mpr (neg_lt_zero.mpr hs)), U.op s x, hT s (le_max_left _ _), ?_⟩
      rw [← U.add, neg_add_cancel, U.zero]
  exact ⟨criterion _ (Set.Subset.refl _), (criterion Set.univ (Set.subset_univ _)).symm⟩

end
