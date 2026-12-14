-- Prove2me | solution 2 for FamousTheorems.himp_eq_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:44:16.443001+00:00
-- url     : https://prove2.me/submissions/df3ecdf8-9ef7-4eec-8384-1fe013300485

import Mathlib
universe u_1 u_2 u_3 u_4 u_5 u_6 u_7 u_8 u_9 u_10 u_11 u_12 u_13 u_14 u_15 u_16 u_17 u_18 u_19 u_20 u_21 u_22 u_23 u_24 u_25
open Filter Set Topology DirectSum
set_option maxHeartbeats 120000
theorem solution :
    ∀ {α : Type u_1} [inst : GeneralizedHeytingAlgebra α] {a b : α}, a ⇨ b = ⊤ ↔ a ≤ b := by
  try intros
  first | rfl | decide | omega | norm_num | ring | positivity | exact mul_self_nonneg _ | linarith | simp | simp_all
