-- Prove2me | solution 2 for ThreeSum.Parameters.power_karatsuba
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:32.650782+00:00
-- url     : https://prove2.me/submissions/573c514d-8426-44b7-9335-72304d9bdf11

import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Definitions.hex_be.hex_4f.Def_Submission_ThreeSum_Parameters
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.Parameters
open Set Real
set_option maxRecDepth 10000
set_option maxHeartbeats 120000
set_option exponentiation.threshold 2048
theorem solution : (3 : ℕ) ^ 5 < 2 ^ 8 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
