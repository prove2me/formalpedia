-- Prove2me | solution 2 for WorkbookCorrected.plus_60880
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:24.288969+00:00
-- url     : https://prove2.me/submissions/9684a573-44c8-42f4-9506-72c1cdf9f151

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 7 2 * (Nat.choose 16 1)) = 336 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
