-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T11_even_t_B_is_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:43:08.068235+00:00
-- url     : https://prove2.me/submissions/61de8e34-a2a8-465c-81e5-b4ffa31e95e0

import Mathlib.Tactic.Ring
import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w r : Nat) (h : 2 ≤ w + r) :
    (w + r - 1) * (w + r - 2) + (w + r) * (w + r - 1) = 2 * ((w + r - 1) * (w + r - 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, w + r = m + 2 := ⟨w + r - 2, by omega⟩
  rw [hm]
  have h1 : m + 2 - 1 = m + 1 := by omega
  have h2 : m + 2 - 2 = m := by omega
  rw [h1, h2]; ring
