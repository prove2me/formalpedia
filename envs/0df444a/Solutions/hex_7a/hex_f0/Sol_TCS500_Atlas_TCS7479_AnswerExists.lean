-- Prove2me | solution 1 for TCS500.Atlas.TCS7479.AnswerExists
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:08:43.535331+00:00
-- url     : https://prove2.me/submissions/54283356-d082-4975-9071-198f610fc542

import Definitions.hex_15.hex_cd.Def_TCS500_Check_7479
theorem solution : ∃ answer : ℝ, TCS500_Check_7479 answer := by
  unfold TCS500_Check_7479 Atlas500.GroupC.TCS7479
  try dsimp only
  apply Exists.intro
  intros
  rw [sub_self, abs_zero]
  norm_num
