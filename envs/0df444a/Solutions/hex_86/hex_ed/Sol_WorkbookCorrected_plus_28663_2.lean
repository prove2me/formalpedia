-- Prove2me | solution 2 for WorkbookCorrected.plus_28663
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:12.829508+00:00
-- url     : https://prove2.me/submissions/571028b8-6838-48bd-86c0-ef5ceb70bb00

import Mathlib.Tactic.NormNum
theorem solution : 1 + 8 + 27 + 64 + 125 + 216 + 343 + 512 + 729 + 1000 + 1331 + 1728 + 2197 + 2744 + 3375 + 4096 + 4913 + 5832 + 6859 + 8000 = 44100 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
