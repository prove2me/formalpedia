-- Prove2me | solution 1 for MindUploadValidation.stratified_permutation_resolution
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:58.294635+00:00
-- url     : https://prove2.me/submissions/19ffd3f0-e6bc-441d-a86e-703187a5288e

import Mathlib
open scoped BigOperators

theorem solution
    {s : ℕ} (n : Fin s → ℕ)
    (T : (∀ j : Fin s, Equiv.Perm (Fin (n j))) → ℝ)
    (observed : ∀ j : Fin s, Equiv.Perm (Fin (n j))) :
    let K := ∏ j, (n j).factorial
    let b := (Finset.univ.filter (fun p => T observed ≤ T p)).card
    Fintype.card (∀ j : Fin s, Equiv.Perm (Fin (n j))) = K ∧
      (1 : ℝ) / (K : ℝ) ≤ (b : ℝ) / (K : ℝ) ∧
      ((b : ℝ) / (K : ℝ) = 1 / (K : ℝ) ↔
        ∀ p, T observed ≤ T p → p = observed) := by
  classical
  let K : ℕ := ∏ j, (n j).factorial
  let S : Finset (∀ j : Fin s, Equiv.Perm (Fin (n j))) :=
    Finset.univ.filter (fun p => T observed ≤ T p)
  have hcard : Fintype.card (∀ j : Fin s, Equiv.Perm (Fin (n j))) = K := by
    simp [K, Fintype.card_pi, Fintype.card_perm]
  have hmem : observed ∈ S := by simp [S]
  have hKnat : 0 < K := by
    rw [← hcard]
    exact Fintype.card_pos_iff.mpr ⟨observed⟩
  have hK : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKnat
  change Fintype.card (∀ j : Fin s, Equiv.Perm (Fin (n j))) = K ∧
    (1 : ℝ) / (K : ℝ) ≤ (S.card : ℝ) / (K : ℝ) ∧
    ((S.card : ℝ) / (K : ℝ) = 1 / (K : ℝ) ↔
      ∀ p, T observed ≤ T p → p = observed)
  refine ⟨hcard, ?_, ?_⟩
  · apply (div_le_div_iff_of_pos_right hK).mpr
    exact_mod_cast Finset.one_le_card.mpr ⟨observed, hmem⟩
  · constructor
    · intro h p hp
      have hc : (S.card : ℝ) = 1 := (div_left_inj' (ne_of_gt hK)).mp h
      have hc' : S.card = 1 := by exact_mod_cast hc
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc'
      have hpa : p = a := by simpa [ha] using (show p ∈ S by simp [S, hp])
      have hoa : observed = a := by simpa [ha] using hmem
      exact hpa.trans hoa.symm
    · intro h
      have hS : S = {observed} := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · exact h p
        · intro hp
          subst p
          exact le_rfl
      rw [hS, Finset.card_singleton, Nat.cast_one]

