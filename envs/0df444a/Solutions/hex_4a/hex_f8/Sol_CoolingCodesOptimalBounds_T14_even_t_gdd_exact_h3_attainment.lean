-- Prove2me | solution 1 for CoolingCodesOptimalBounds.T14_even_t_gdd_exact_h3_attainment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:46:59.608006+00:00
-- url     : https://prove2.me/submissions/85d360e7-f957-472f-9cf5-db4c510fb5e6

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w r m : Nat) (hw : 4 ≤ w) (hr : 1 ≤ r) (hm : m < w + r - 1) :
    2 * ((w + r) - (w - 1)) = 2 * r + 2 ∧
    (2 * m * (w + r)) / (2 * (w + r - 1)) = m := by
  refine ⟨by omega, ?_⟩
  have hpos : 0 < 2 * (w + r - 1) := by omega
  have h1 : (w + r - 1) + 1 = w + r := by omega
  have h2 : 2 * m * (w + r - 1) = 2 * (w + r - 1) * m := by
    rw [Nat.mul_assoc, Nat.mul_comm m (w + r - 1), ← Nat.mul_assoc]
  have hexp : 2 * m * (w + r) = 2 * (w + r - 1) * m + 2 * m := by
    calc 2 * m * (w + r)
        = 2 * m * ((w + r - 1) + 1) := by rw [h1]
      _ = 2 * m * (w + r - 1) + 2 * m * 1 := Nat.mul_add (2 * m) (w + r - 1) 1
      _ = 2 * (w + r - 1) * m + 2 * m := by rw [h2, Nat.mul_one]
  have hlt : 2 * m < 2 * (w + r - 1) := by omega
  rw [hexp, Nat.mul_add_div hpos, Nat.div_eq_of_lt hlt, Nat.add_zero]
