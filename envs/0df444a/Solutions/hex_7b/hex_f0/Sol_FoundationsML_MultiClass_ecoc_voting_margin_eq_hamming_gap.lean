-- Prove2me | solution 1 for FoundationsML.MultiClass.ecoc_voting_margin_eq_hamming_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:23:38.271625+00:00
-- url     : https://prove2.me/submissions/578a698f-7853-4ac3-acb2-36d399ce1b25

import Mathlib

open Finset in
theorem solution {L : Type*} [Fintype L] [DecidableEq L] [Nontrivial L] (T : ℕ) (hT : 0 < T)
    (M : L → Fin T → ℤ) (b : Fin T → ℤ) (y : L) :
    let g : L → ℝ := fun l => (1 / (T : ℝ)) * ∑ t, (if M l t = b t then (1 : ℝ) else 0)
    let dist : L → ℝ := fun l => ((univ.filter fun t => M l t ≠ b t).card : ℝ)
    (g y - (univ.erase y).sup' univ_nontrivial.erase_nonempty g =
        ((univ.erase y).inf' univ_nontrivial.erase_nonempty dist - dist y) / T) ∧
      (0 < g y - (univ.erase y).sup' univ_nontrivial.erase_nonempty g ↔
        ∀ l, l ≠ y → dist y < dist l) := by
  intro g dist
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  have hg : ∀ l, g l = ((T : ℝ) - dist l) / T := by
    intro l
    simp only [g, dist]
    have h1 : ∑ t, (if M l t = b t then (1 : ℝ) else 0) =
        ((univ.filter fun t => M l t = b t).card : ℝ) := by
      rw [sum_boole]
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin T)))
      (fun t => M l t = b t)
    simp only [card_univ, Fintype.card_fin] at h2
    rw [h1]
    have h3 : ((univ.filter fun t => M l t = b t).card : ℝ) =
        T - ((univ.filter fun t => ¬ M l t = b t).card : ℝ) := by
      rw [eq_sub_iff_add_eq]; exact_mod_cast h2
    rw [h3]; field_simp
  have hne := (univ_nontrivial (α := L)).erase_nonempty (a := y)
  obtain ⟨l0, hl0, hinf⟩ := exists_mem_eq_inf' hne dist
  have hsup : (univ.erase y).sup' hne g = ((T : ℝ) - (univ.erase y).inf' hne dist) / T := by
    apply le_antisymm
    · refine sup'_le _ _ fun l hl => ?_
      rw [hg l]
      apply div_le_div_of_nonneg_right _ hTR.le
      linarith [inf'_le dist hl]
    · rw [hinf, ← hg l0]; exact le_sup' g hl0
  have heq : g y - (univ.erase y).sup' hne g =
      ((univ.erase y).inf' hne dist - dist y) / T := by
    rw [hsup, hg y]; field_simp; ring
  refine ⟨heq, ?_⟩
  rw [heq, div_pos_iff_of_pos_right hTR, sub_pos]
  constructor
  · intro h l hl
    exact lt_of_lt_of_le h (inf'_le dist (mem_erase.2 ⟨hl, mem_univ l⟩))
  · intro h
    rw [hinf]; exact h l0 (mem_erase.1 hl0).1
