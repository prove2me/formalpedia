-- Prove2me | solution 1 for PlancherelHookResolventSharp.odd_harmonic_telescope_step_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:12:28.191535+00:00
-- url     : https://prove2.me/submissions/fa1ee5cd-c8f9-4afa-b81c-f15deed06851

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution (r : Int) :
    2 * (r - 1) = (2 * r - 3) - r * (2 * r - 3) + (r - 1) * (2 * r - 1) := by
  have e1 : r * (2 * r - 3) = 2 * r * r - 3 * r := by
    rw [Int.mul_sub]; have : r * (2 * r) = 2 * r * r := by rw [← Int.mul_assoc, Int.mul_comm r 2];
    rw [this]; have : r * 3 = 3 * r := Int.mul_comm r 3; rw [this]
  have e2 : (r - 1) * (2 * r - 1) = 2 * r * r - 3 * r + 1 := by
    rw [Int.sub_mul, Int.one_mul, Int.mul_sub, Int.mul_one]
    have : r * (2 * r) = 2 * r * r := by rw [← Int.mul_assoc, Int.mul_comm r 2]
    omega
  omega
