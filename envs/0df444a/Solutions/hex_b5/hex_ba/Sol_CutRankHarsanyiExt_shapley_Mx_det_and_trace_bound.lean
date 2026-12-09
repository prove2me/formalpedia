-- Prove2me | solution 1 for CutRankHarsanyiExt.shapley_Mx_det_and_trace_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:01:09.525596+00:00
-- url     : https://prove2.me/submissions/7cec5fbb-028f-43ba-98d1-3bfeef0576f8

import Definitions.hex_eb.hex_cb.Def_CutRankHarsanyiExt_94TSDS

open CutRankHarsanyiExt CutRankHarsanyiExt.ZPhi

theorem solution
    (u v : Int) (hu0 : 0 ≤ u) (huv : u ≤ v) :
    (v - u) * v - u * (-v) = v * v ∧
    (v - u) * (v - u) + u * u + v * v + v * v = 3 * (v * v) - 2 * (u * (v - u)) ∧
    (v - u) * (v - u) + u * u + v * v + v * v ≤ 3 * (v * v) := by
  have hdet : (v - u) * v - u * (-v) = v * v := by
    rw [Int.sub_mul, Int.mul_neg, Int.mul_comm u v]
    omega
  have htr : (v - u) * (v - u) + u * u + v * v + v * v = 3 * (v * v) - 2 * (u * (v - u)) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_sub, Int.mul_comm v u]
    omega
  have hnn : 0 ≤ u * (v - u) := Int.mul_nonneg hu0 (by omega)
  exact ⟨hdet, htr, by omega⟩
