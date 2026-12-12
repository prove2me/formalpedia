-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.strict_rank2_rank3_separation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:06:15.39246+00:00
-- url     : https://prove2.me/submissions/0acb7d60-7cac-4347-bdef-49da910eee6d

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution : (5245 : Int) < 5337 := by norm_num
