-- Prove2me | solution 1 for IQCAlg.ConvexIQC.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:53:21.104582+00:00
-- url     : https://prove2.me/submissions/a0c2063f-d37a-4250-b287-5965fee92ed8

import Mathlib.Tactic.Linarith
import Theorems.hex_1d.hex_34.Thm_IQCAlg_ConvexIQC_lemma_10

set_option autoImplicit false
open scoped InnerProductSpace
open IQCAlg.ConvexIQC

-- Specializes carlok's verified lemma_10, accepted submission
-- d4841b25-2076-4c8e-a22c-decdd334eb2f (public Apache-2.0 contribution).
theorem solution {d : ℕ} (f : ℕ → E d → ℝ) (m L : ℝ) (hf : ∀ k, InSmL (f k) m L)
    (ys us : E d) (hus : ∀ k, gradient (f k) ys = us) :
    ∀ (y : ℕ → E d) (k : ℕ),
      0 ≤ -2 * m * L * ‖y k - ys‖ ^ 2
        + 2 * (L + m) * ⟪y k - ys, gradient (f k) (y k) - us⟫_ℝ
        - 2 * ‖gradient (f k) (y k) - us‖ ^ 2 := by
  intro y k
  have hs := IQCAlg.ConvexIQC.lemma_10 (f k) m L (hf k) ys 0 1
    (le_refl 0) zero_le_one (le_refl 1) zero_lt_one (fun _ => y k) 0
  simp only [Finset.range_zero, Finset.sum_empty, add_zero] at hs
  dsimp only [sTerm, ut, yt] at hs
  rw [hus k] at hs
  generalize hA : y k - ys = A at hs ⊢
  generalize hB : gradient (f k) (y k) - us = B at hs ⊢
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm] at hs
  nlinarith

#print axioms solution
