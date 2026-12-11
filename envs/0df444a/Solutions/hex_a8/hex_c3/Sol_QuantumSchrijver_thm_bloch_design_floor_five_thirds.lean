-- Prove2me | solution 1 for QuantumSchrijver.thm_bloch_design_floor_five_thirds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:42:42.243885+00:00
-- url     : https://prove2.me/submissions/fbefb5b3-f0d5-4c25-824d-00356c02b1ca

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (x y z : Int) :
    (x + y + z) * (x + y + z) ≤ 3 * (x * x + y * y + z * z) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]
