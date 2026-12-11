-- Prove2me | solution 1 for BarnardSteinerbergerSharp.burchard_strict_triangle
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:51:00.336585+00:00
-- url     : https://prove2.me/submissions/836bc442-f347-4938-a3f4-23f1e67c03b0

theorem solution (W l1 l2 : Int)
    (hl1_gt_W : W < l1) (hl1_lt_sum : l1 < W + l2)
    (hl2_lt_sum : l2 < l1 + W) (_hl2_pos : 0 < l2) :
    W < l1 + l2 ∧ l2 < l1 + W ∧ l1 < l2 + W := by
  have h1 : W < l1 + l2 := by omega
  have h3 : l1 < l2 + W := by omega
  exact ⟨h1, hl2_lt_sum, h3⟩
