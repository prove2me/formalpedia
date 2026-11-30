-- Prove2me | solution 1 for ConstGapCircuits.main_spectral_gaps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:09:31.57033+00:00
-- url     : https://prove2.me/submissions/a9dfe661-fe42-4ae7-b7d8-317837812fcc

import Theorems.hex_16.hex_56.Thm_ConstGapCircuits_pauli_rotation_gap
import Theorems.hex_a6.hex_78.Thm_ConstGapCircuits_pauli_clifford_gap
import Theorems.hex_54.hex_d1.Thm_ConstGapCircuits_brickwork_unitary_gap
import Theorems.hex_33.hex_b1.Thm_ConstGapCircuits_brickwork_clifford_gap
import Theorems.hex_0a.hex_51.Thm_ConstGapCircuits_CG_brcc_two_gap

open ConstGapCircuits

theorem solution :
    (∀ n : ℕ, 1 ≤ n → (1 / (2 : ℝ)^4) < spectralGap (rpr n)) ∧
    (∀ n : ℕ, 1 ≤ n → (1 / (2 : ℝ)^3) < spectralGap (rpcr n)) ∧
    (∀ n : ℕ, 2 ≤ n → (1 / (2 : ℝ)^53) < spectralGap (bruc n)) ∧
    (∀ n : ℕ, 2 ≤ n → (1 / (2 : ℝ)^7) < spectralGap (brcc n)) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => brickwork_unitary_gap n hn, fun n hn => ?_⟩
  · obtain ⟨h1, h2⟩ := pauli_rotation_gap n hn
    have : (1 / (2 : ℝ)^4) = 1 / 16 := by norm_num
    rw [this]; linarith
  · obtain ⟨h1, h2⟩ := pauli_clifford_gap n hn
    have : (1 / (2 : ℝ)^3) = 1 / 8 := by norm_num
    rw [this]; linarith
  · rcases Nat.lt_or_ge n 3 with h | h
    · have : n = 2 := by omega
      subst this
      rw [CG.brcc_two_gap]; norm_num
    · have := brickwork_clifford_gap n h
      have h7 : (1 / (2 : ℝ)^7) < 1 / 80 := by norm_num
      linarith
