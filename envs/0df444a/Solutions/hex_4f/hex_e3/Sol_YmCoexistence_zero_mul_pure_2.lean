-- Prove2me | solution 2 for YmCoexistence.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:24:36.811176+00:00
-- url     : https://prove2.me/submissions/08d45baa-574d-4502-9559-18499aeb0c06

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD

open YmCoexistence

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
