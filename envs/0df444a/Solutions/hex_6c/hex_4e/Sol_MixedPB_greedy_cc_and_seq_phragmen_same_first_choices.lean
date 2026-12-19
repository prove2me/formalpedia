-- Prove2me | solution 1 for MixedPB.greedy_cc_and_seq_phragmen_same_first_choices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:30:53.300703+00:00
-- url     : https://prove2.me/submissions/6e26b25d-64f0-45d4-94bd-1efbbb2387a8

import Theorems.hex_8c.hex_7a.Thm_MixedPB_seq_phragmen_zero_load_step_iff_value_greedy_step
import Theorems.hex_e7.hex_7f.Thm_MixedPB_greedy_cc_unrepresented_step_iff_value_greedy_step

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (p : P) :
    (AffordableAt I B ∅ p ∧
        ∀ q, AffordableAt I B ∅ q → greedyCCScore I ∅ q ≤ greedyCCScore I ∅ p) ↔
      (AffordableAt I B ∅ p ∧ ∃ t, phragmenEarned I (fun _ => 0) p t = I.cost p ∧
        ∀ q, AffordableAt I B ∅ q → ∀ s < t, phragmenEarned I (fun _ => 0) q s < I.cost q) := by
  rw [(greedy_cc_unrepresented_step_iff_value_greedy_step I B ∅ (fun i => by simp)).2 p,
    seq_phragmen_zero_load_step_iff_value_greedy_step I B ∅ p]
