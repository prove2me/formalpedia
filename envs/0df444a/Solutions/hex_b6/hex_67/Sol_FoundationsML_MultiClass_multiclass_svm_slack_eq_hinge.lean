-- Prove2me | solution 1 for FoundationsML.MultiClass.multiclass_svm_slack_eq_hinge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:40:35.092051+00:00
-- url     : https://prove2.me/submissions/389d34ce-3c1b-435d-8a1d-a2a35eeaefb9

import Mathlib

theorem solution {X E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype Y] [DecidableEq Y] [Nontrivial Y]
    (Φ : X → E) (W : Y → E) (x : X) (yi : Y) :
    (∀ t : ℝ, (0 ≤ t ∧ ∀ l, l ≠ yi → inner ℝ (W l) (Φ x) + 1 - t ≤ inner ℝ (W yi) (Φ x)) ↔
      max 0 (1 - (inner ℝ (W yi) (Φ x) - (Finset.univ.erase yi).sup'
        Finset.univ_nontrivial.erase_nonempty (fun l => inner ℝ (W l) (Φ x)))) ≤ t) ∧
    ((if ∃ l, l ≠ yi ∧ inner ℝ (W yi) (Φ x) ≤ inner ℝ (W l) (Φ x) then (1 : ℝ) else 0) ≤
      max 0 (1 - (inner ℝ (W yi) (Φ x) - (Finset.univ.erase yi).sup'
        Finset.univ_nontrivial.erase_nonempty (fun l => inner ℝ (W l) (Φ x))))) := by
  set M := (Finset.univ.erase yi).sup' Finset.univ_nontrivial.erase_nonempty
    (fun l => inner ℝ (W l) (Φ x)) with hM
  set s := inner ℝ (W yi) (Φ x)
  constructor
  · intro t
    constructor
    · rintro ⟨ht0, ht⟩
      refine max_le ht0 ?_
      obtain ⟨l, hl, hlM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nontrivial.erase_nonempty
        (fun l => inner ℝ (W l) (Φ x))
      have := ht l (Finset.ne_of_mem_erase hl)
      rw [← hM] at hlM
      rw [hlM]; linarith
    · intro h
      refine ⟨le_trans (le_max_left _ _) h, fun l hl => ?_⟩
      have h1 : inner ℝ (W l) (Φ x) ≤ M :=
        Finset.le_sup' (fun l => inner ℝ (W l) (Φ x)) (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
      have h2 := le_trans (le_max_right _ _) h
      linarith
  · split_ifs with hex
    · obtain ⟨l, hl, hle⟩ := hex
      have h1 : inner ℝ (W l) (Φ x) ≤ M :=
        Finset.le_sup' (fun l => inner ℝ (W l) (Φ x)) (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩)
      refine le_trans ?_ (le_max_right _ _)
      linarith
    · exact le_max_left _ _
