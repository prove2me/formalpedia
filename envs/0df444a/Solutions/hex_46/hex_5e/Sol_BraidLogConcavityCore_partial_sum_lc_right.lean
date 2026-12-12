-- Prove2me | solution 1 for BraidLogConcavityCore.partial_sum_lc_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:09:35.650735+00:00
-- url     : https://prove2.me/submissions/26483cd0-430e-4ec5-8219-6ea65080e6e2

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (Sm g gp : Int) (hSm : 0 ≤ Sm) (hg : 0 ≤ g) (hdec : gp ≤ g) :
    Sm * (Sm + g + gp) ≤ (Sm + g) ^ 2 := by
  have hsq : (Sm + g) ^ 2 = (Sm + g) * (Sm + g) := by simp [Int.pow_succ]
  rw [hsq, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_add]
  have h1 : Sm * gp ≤ Sm * g := Int.mul_le_mul_of_nonneg_left hdec hSm
  have h2 : 0 ≤ g * g := Int.mul_nonneg hg hg
  have h3 : g * Sm = Sm * g := Int.mul_comm g Sm
  omega
