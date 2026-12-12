-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T11_even_t_B_is_perfect_square
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:46:14.543054+00:00
-- url     : https://prove2.me/submissions/f927e84b-cc1e-4a1c-a4ee-dca47f2e40f4

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w r : Nat) (h : 2 ≤ w + r) :
    (w + r - 1) * (w + r - 2) + (w + r) * (w + r - 1) = 2 * ((w + r - 1) * (w + r - 1)) := by
  obtain ⟨m, hm⟩ : ∃ m, w + r - 1 = m + 1 := ⟨w + r - 2, by omega⟩
  have h1 : w + r - 2 = m := by omega
  have h2 : w + r = m + 2 := by omega
  rw [hm, h1, h2]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega
