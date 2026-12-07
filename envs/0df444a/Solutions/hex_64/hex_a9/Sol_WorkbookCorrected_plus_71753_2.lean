-- Prove2me | solution 2 for WorkbookCorrected.plus_71753
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:10.234906+00:00
-- url     : https://prove2.me/submissions/017518eb-2909-4fa7-b23e-82e8459b61ef

import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum
theorem solution : (2 : ℕ) ^ 8 - 2 ^ 5 - 2 ^ 5 + 2 ^ 2 = 196 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
