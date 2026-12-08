-- Prove2me | solution 2 for WorkbookCorrected.plus_62454
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:43:53.709592+00:00
-- url     : https://prove2.me/submissions/67381b62-9bdd-418c-9265-d3d83f8f70db

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : 77  ^  10 ≥ 2  ^  10 * ((Nat.factorial 10))  ^  2 := by 
  first | rfl | trivial | tauto
