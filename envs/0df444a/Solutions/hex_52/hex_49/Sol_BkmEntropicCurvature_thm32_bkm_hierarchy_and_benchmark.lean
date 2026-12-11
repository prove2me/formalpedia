-- Prove2me | solution 1 for BkmEntropicCurvature.thm32_bkm_hierarchy_and_benchmark
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:20:11.525972+00:00
-- url     : https://prove2.me/submissions/986d0815-d4bb-4ba5-8f27-de40ebd5b45c

import Mathlib

theorem solution : ((14 : Int) < 15) /\ ((15 : Int) < 21) /\
    (forall k a g : Int, k <= a -> a <= g -> k <= g) := by
  refine ⟨by norm_num, by norm_num, fun k a g h1 h2 => by omega⟩
