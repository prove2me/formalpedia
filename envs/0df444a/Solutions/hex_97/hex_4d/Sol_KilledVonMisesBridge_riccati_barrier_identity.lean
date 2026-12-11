-- Prove2me | solution 1 for KilledVonMisesBridge.riccati_barrier_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:06:09.729229+00:00
-- url     : https://prove2.me/submissions/441d5286-ff36-4893-9bfe-31b7161bcd8f

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S

open KilledVonMisesBridge

theorem solution (x a r U : Rat)
    (hr : r * r = a * a + x * x)
    (hU : U * (a + r) = x)
    (hx : x ≠ 0) :
    x * (1 - U * U) = 2 * a * U := by
  have h1 : (U * (a + r)) * (U * (a + r)) = x * x := by rw [hU]
  have h2 : U * U * (a * a + 2 * a * r + r * r) = x * x := by
    have hexp : (U * (a + r)) * (U * (a + r)) = U * U * (a * a + 2 * a * r + r * r) := by grind
    rw [← hexp]; exact h1
  rw [hr] at h2
  have h4 : 2 * a * U * (U * (a + r)) + U * U * x * x = x * x := by grind
  rw [hU] at h4
  have h5 : x * (2 * a * U + U * U * x - x) = 0 := by grind
  have h6 : 2 * a * U + U * U * x - x = 0 := by
    rcases Rat.mul_eq_zero.mp h5 with hx0 | hzero
    · exact absurd hx0 hx
    · exact hzero
  grind
