-- Prove2me | solution 2 for FriedCrossing.Derived.two_add_one_le_three
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:55:49.61822+00:00
-- url     : https://prove2.me/submissions/ceda6842-e70c-4c4b-ad33-55a2076a52de

import Mathlib
import Definitions.hex_d0.hex_fb.Def_B1s_fried_crossing_purezeros_9_08
import Definitions.hex_ab.hex_37.Def_B1s_fried_cluster_matrices_9_10
set_option autoImplicit true
set_option linter.style.header false
open FriedCrossing
open Filter Topology Matrix Polynomial
open FriedCrossing.Derived
open Regularity HQuot Hadamard ClusterMatrix Ledger
set_option maxHeartbeats 120000
theorem solution : (2 : WithTop ℕ∞) + 1 ≤ 3 := by
  try intros
  first | rfl | trivial | assumption | omega | ring | abel | norm_num | positivity | exact mul_self_nonneg _ | linarith | exact le_rfl | exact bot_le | decide | simp | simp_all
