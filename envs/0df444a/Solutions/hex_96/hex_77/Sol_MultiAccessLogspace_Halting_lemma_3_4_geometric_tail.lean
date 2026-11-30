-- Prove2me | solution 1 for MultiAccessLogspace.Halting.lemma_3_4_geometric_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:27.302309+00:00
-- url     : https://prove2.me/submissions/fb5dd219-51c0-44eb-8130-e9fd8636be60

import Mathlib

theorem solution (d : ℕ) : 1 - ∑ h ∈ Finset.Icc 1 d, (2 : ℝ)⁻¹ ^ h = (2 : ℝ)⁻¹ ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← sub_sub, ih, pow_succ]
    ring
