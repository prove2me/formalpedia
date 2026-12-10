-- Prove2me | solution 1 for GaussianEllipticWickTuran.elliptic_taylor_step_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:00:38.537411+00:00
-- url     : https://prove2.me/submissions/367916c3-75c5-4ebb-9677-5722712a4d54

import Definitions.hex_99.hex_e6.Def_GaussianEllipticWickTuran_9NCB4D

open GaussianEllipticWickTuran

theorem solution (n : Nat) :
    0 < (2 * n + 1) * (2 * n + 1) ∧ 0 < (2 * n + 2) * (2 * n + 2) := by
  constructor
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
