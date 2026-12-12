-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T20_concrete_even_t_residual_jumps
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:48:28.172593+00:00
-- url     : https://prove2.me/submissions/4737b206-ca7e-4184-a992-d35051067392

import Mathlib.Tactic
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution :
    3 * (6 * 5) / 2 = 45 ∧ 6 * 6 < 45 ∧
    3 * (7 * 6) / 2 = 63 ∧ 7 * 7 < 63 ∧
    3 * (8 * 7) / 2 = 84 ∧ 8 * 8 < 84 ∧
    (2 * 2 + 1) * (8 + 2 - 1) = 45 ∧ 2 * 23 ≥ 45 := by norm_num
