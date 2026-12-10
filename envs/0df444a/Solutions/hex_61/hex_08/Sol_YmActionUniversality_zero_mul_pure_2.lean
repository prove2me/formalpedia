-- Prove2me | solution 2 for YmActionUniversality.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:48:25.867994+00:00
-- url     : https://prove2.me/submissions/b78f9ab2-15c2-4202-b2bd-7e74b0cfc828

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
