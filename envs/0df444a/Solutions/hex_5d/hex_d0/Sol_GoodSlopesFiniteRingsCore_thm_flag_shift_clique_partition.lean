-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_flag_shift_clique_partition
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:12:54.992095+00:00
-- url     : https://prove2.me/submissions/50ef8c42-251e-483e-9018-c7e78470d1d0

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (q e : Nat) (hq : 2 ≤ q) (he : 2 ≤ e) :
    q * ((q - 1) * q ^ (e - 2)) = (q - 1) * q ^ (e - 1) ∧ q - 1 < q := by
  constructor
  · have hexp : e - 1 = (e - 2) + 1 := by omega
    rw [hexp, Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm q (q ^ (e - 2))]
  · omega
