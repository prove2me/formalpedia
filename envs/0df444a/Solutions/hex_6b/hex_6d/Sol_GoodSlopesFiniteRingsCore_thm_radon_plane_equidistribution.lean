-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_radon_plane_equidistribution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:10:51.631575+00:00
-- url     : https://prove2.me/submissions/c0497688-9ef2-4f0b-ba63-2d18c4a18b23

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (q M n : Nat)
    (hsum : (q + 1) * M = q * n + q * M) : q * n = M := by
  have h1 : (q + 1) * M = q * M + M := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1, Nat.add_comm (q * n) (q * M)] at hsum
  exact (Nat.add_left_cancel hsum).symm
