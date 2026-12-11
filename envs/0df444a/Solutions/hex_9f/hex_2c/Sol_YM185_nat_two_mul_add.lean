-- Prove2me | solution 1 for YM185.nat_two_mul_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:48:46.454437+00:00
-- url     : https://prove2.me/submissions/e6fe0bdb-c1e1-450e-b1e2-13f64948db62

import Definitions.hex_a0.hex_ec.Def_Core_9VDV91

open YM185

theorem solution (u v : Nat) : 2 * u + 2 * v = 2 * (u + v) :=
  (Nat.mul_add 2 u v).symm
