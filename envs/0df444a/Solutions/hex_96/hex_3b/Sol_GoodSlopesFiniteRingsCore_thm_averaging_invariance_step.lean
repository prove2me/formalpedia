-- Prove2me | solution 1 for GoodSlopesFiniteRingsCore.thm_averaging_invariance_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:12:32.147294+00:00
-- url     : https://prove2.me/submissions/75377ba4-453e-41c3-bec0-6c90271c8672

import Definitions.hex_ae.hex_52.Def_GoodSlopesFiniteRingsCore_8MWA0S

open GoodSlopesFiniteRingsCore

theorem solution (q b1 b2 C : Nat) (hq : 1 ≤ q)
    (h1 : q = q * b1 + C) (h2 : q = q * b2 + C) : b1 = b2 := by
  have heq : q * b1 + C = q * b2 + C := h1.symm.trans h2
  have hmul : q * b1 = q * b2 := Nat.add_right_cancel heq
  exact Nat.eq_of_mul_eq_mul_left hq hmul
