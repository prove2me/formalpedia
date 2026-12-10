-- Prove2me | solution 1 for HuKim2026AlternatingSum.avgInv_X
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T02:53:15.186412+00:00
-- url     : https://prove2.me/submissions/e34509b0-bbf1-4787-b4af-3a8a6a9a8276

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

open HuKim2026AlternatingSum Polynomial Finset Filter Topology

theorem solution : avgInv X = X - C (1 / 2) := by
  have hd : (X : ℚ[X]).natDegree = 1 := natDegree_X
  have h1 : delta X = (1 : ℚ[X]) := by
    simp [delta, shift]
  have h2 : delta (1 : ℚ[X]) = 0 := by
    simp [delta, shift]
  simp [avgInv, hd, Finset.sum_range_succ, h1, h2]
  rw [sub_eq_add_neg, ← C_neg]
  norm_num
