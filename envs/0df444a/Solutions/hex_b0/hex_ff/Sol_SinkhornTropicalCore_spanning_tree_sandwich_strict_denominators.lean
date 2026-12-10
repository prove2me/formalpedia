-- Prove2me | solution 1 for SinkhornTropicalCore.spanning_tree_sandwich_strict_denominators
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:10:14.140552+00:00
-- url     : https://prove2.me/submissions/2b516b95-e9e7-4ec9-80ff-bfc24aeb2307

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (M k q d : Int)
    (hM : 0 < M) (hk : 0 < k) (hden : 0 < d) (hq : 0 ≤ q) :
    (d - q) * M < d * (M + k) := by
  nlinarith [mul_nonneg hq hM.le, mul_pos hden hk]
