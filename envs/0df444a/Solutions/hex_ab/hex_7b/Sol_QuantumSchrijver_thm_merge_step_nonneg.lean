-- Prove2me | solution 1 for QuantumSchrijver.thm_merge_step_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:41:05.320315+00:00
-- url     : https://prove2.me/submissions/e6163d89-9311-4554-97c9-b63ac85db0bd

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (a b R S : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : R ≤ S) :
    0 ≤ a * b * (S - R) := by
  exact mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hR)
