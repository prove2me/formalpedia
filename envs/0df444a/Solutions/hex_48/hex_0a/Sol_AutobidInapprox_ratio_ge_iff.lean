-- Prove2me | solution 1 for AutobidInapprox.ratio_ge_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:24:09.969571+00:00
-- url     : https://prove2.me/submissions/2165bbe5-43cc-4404-a0f7-f1df8ef74b5f

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (i : N) (t : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (hP : 0 < I.cumPayment m x i t) :
    ENNReal.ofReal (1 + s) ≤ I.ratio m x i t ↔
      (1 + s) * I.cumPayment m x i t ≤ I.cumValue x i t := by
  unfold Instance.ratio
  have h0 : ENNReal.ofReal (I.cumPayment m x i t) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hP
  rw [ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff']
  have hpos : 0 < (1 + s) * I.cumPayment m x i t := mul_pos (by linarith) hP
  constructor
  · rintro (h | h)
    · exact h
    · linarith
  · intro h; exact Or.inl h
