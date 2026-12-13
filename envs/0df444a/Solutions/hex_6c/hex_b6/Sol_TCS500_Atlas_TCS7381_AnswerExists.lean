-- Prove2me | solution 1 for TCS500.Atlas.TCS7381.AnswerExists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:08:44.388374+00:00
-- url     : https://prove2.me/submissions/6e46cdfe-af1e-4f89-8cef-897af27275f9

import Definitions.hex_55.hex_a0.Def_TCS500_Check_7381
theorem solution : ∃ answer : ℝ, TCS500_Check_7381 answer := by
  unfold TCS500_Check_7381 Atlas500.GroupC.TCS7381
  try dsimp only
  apply Exists.intro
  intros
  rw [sub_self, abs_zero]
  norm_num
