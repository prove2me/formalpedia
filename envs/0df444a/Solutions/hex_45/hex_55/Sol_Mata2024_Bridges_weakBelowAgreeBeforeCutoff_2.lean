-- Prove2me | solution 2 for Mata2024.Bridges.weakBelowAgreeBeforeCutoff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:53:59.139141+00:00
-- url     : https://prove2.me/submissions/3a9d518d-7123-4703-9a67-b37a8dd2986c

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Mata2024
open scoped NNReal ENNReal
set_option autoImplicit false


theorem solution (Y Z : ℝ≥0 → ℝ) (s : WithTop ℝ≥0) (a : ℝ)
    (h : ∀ t : ℝ≥0, (t:WithTop ℝ≥0) < s → Y t=Z t)
    (hs : Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () < s ∨ s=⊤) :
    Mata2024.weakBelow (fun t (_ : Unit) => Z t) a () =
      Mata2024.weakBelow (fun t (_ : Unit) => Y t) a () := by
  rcases hs with hs | rfl
  · have L : ∀ S : Set (WithTop ℝ≥0), sInf S < s → sInf S = sInf (S ∩ Iio s) := by
      intro S hS
      apply le_antisymm (sInf_le_sInf inter_subset_left)
      by_contra hc
      push_neg at hc
      obtain ⟨b, hb, hbl⟩ := sInf_lt_iff.1 (lt_min hc hS)
      have := sInf_le (show b ∈ S ∩ Iio s from ⟨hb, lt_of_lt_of_le hbl (min_le_right _ _)⟩)
      exact absurd (lt_of_lt_of_le hbl (min_le_left _ _)) (not_lt.2 this)
    have key : {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, Z u ≤ a ∧ t = u} ∩ Iio s =
        {t : WithTop ℝ≥0 | ∃ u : ℝ≥0, Y u ≤ a ∧ t = u} ∩ Iio s := by
      ext t; simp only [mem_inter_iff, mem_setOf_eq, mem_Iio]; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hl⟩; exact ⟨⟨u, by rw [h u hl]; exact hu, rfl⟩, hl⟩
      · rintro ⟨⟨u, hu, rfl⟩, hl⟩; exact ⟨⟨u, by rw [← h u hl]; exact hu, rfl⟩, hl⟩
    simp only [Mata2024.weakBelow] at hs ⊢
    apply le_antisymm
    · rw [L _ hs, ← key]; exact sInf_le_sInf inter_subset_left
    · by_contra hc
      push_neg at hc
      have h2 := L _ (lt_trans hc hs)
      rw [key, ← L _ hs] at h2
      exact absurd hc (not_lt.2 h2.ge)
  · have : Y = Z := funext fun t => h t (WithTop.coe_lt_top t)
    rw [this]
