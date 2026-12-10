-- Prove2me | solution 1 for StrassenSpectrumObstruction.ringSum_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:43:40.848304+00:00
-- url     : https://prove2.me/submissions/6d8f3fcc-32ca-4572-9cf4-b03b1e4c5db4

import Definitions.hex_be.hex_b4.Def_StrassenSpectrumObstruction_81X8ZP

open StrassenSpectrumObstruction

theorem solution {K : Type} (R : CommRingOps K) :
    ∀ n : Nat, ringSum R n (fun _ => R.zero) = R.zero
  | 0 => rfl
  | k + 1 => by
      simp only [ringSum]
      rw [solution R k, R.zero_add]
