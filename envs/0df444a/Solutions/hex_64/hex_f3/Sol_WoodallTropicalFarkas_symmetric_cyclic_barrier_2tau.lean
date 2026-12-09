-- Prove2me | solution 1 for WoodallTropicalFarkas.symmetric_cyclic_barrier_2tau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:56:03.88239+00:00
-- url     : https://prove2.me/submissions/a5013a28-c50f-4106-adb1-1d67b8afe6eb

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (tau : Int) :
    let rho := 2 * tau
    let k := 2 * tau - 1
    (-rho + 2 + k = 1) /\ (tau * k - tau * rho = -tau) := by
  constructor
  · omega
  · have h1 : tau * (2 * tau - 1) - tau * (2 * tau) = -(tau * 1) := by
      rw [Int.mul_sub, Int.mul_one]; omega
    omega
