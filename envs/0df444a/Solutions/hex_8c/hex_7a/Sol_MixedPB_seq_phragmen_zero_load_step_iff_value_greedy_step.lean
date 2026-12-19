-- Prove2me | solution 1 for MixedPB.seq_phragmen_zero_load_step_iff_value_greedy_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:12:13.015773+00:00
-- url     : https://prove2.me/submissions/0958a6b5-85e2-4f37-9f7e-edc2a91880b7

import Theorems.hex_fd.hex_86.Thm_MixedPB_seq_phragmen_first_step_from_zero_loads
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (p : P) :
    (AffordableAt I B S p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B S q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) ↔
      (AffordableAt I B S p ∧ ∀ q, AffordableAt I B S q →
        projectValue I (fun _ => 1) q ≤ projectValue I (fun _ => 1) p) := by
  have hN : ∀ q, (0 : ℝ) < (supporters I q).card := fun q => by
    exact_mod_cast Finset.card_pos.mpr (I.support_nonempty q)
  have hval : ∀ q, projectValue I (fun _ => 1) q = 1 / (I.cost q / (supporters I q).card) := by
    intro q; unfold projectValue; field_simp
  have hearn : ∀ q t, phragmenEarned I (fun _ => 0) q t = (supporters I q).card * max 0 t := by
    intro q t; unfold phragmenEarned; simp [Finset.sum_const]
  constructor
  · rintro ⟨haff, t, ht, hmin⟩
    refine ⟨haff, fun q hq => ?_⟩
    have h := (seq_phragmen_first_step_from_zero_loads I B S p t ht hmin).2 q hq
    rw [hval, hval]
    exact one_div_le_one_div_of_le (div_pos (I.cost_pos p) (hN p)) h
  · rintro ⟨haff, hmax⟩
    refine ⟨haff, I.cost p / (supporters I p).card, ?_, ?_⟩
    · rw [hearn, max_eq_right (div_pos (I.cost_pos p) (hN p)).le]
      field_simp [(hN p).ne']
    · intro q hq s hs
      have h := hmax q hq
      rw [hval, hval] at h
      have hle : I.cost p / (supporters I p).card ≤ I.cost q / (supporters I q).card :=
        (one_div_le_one_div (div_pos (I.cost_pos q) (hN q)) (div_pos (I.cost_pos p) (hN p))).mp h
      rw [hearn]
      rcases le_total 0 s with h0 | h0
      · rw [max_eq_right h0]
        have : s < I.cost q / (supporters I q).card := lt_of_lt_of_le hs hle
        rw [lt_div_iff₀ (hN q)] at this
        linarith
      · rw [max_eq_left h0]; simpa using I.cost_pos q
