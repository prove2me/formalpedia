-- Prove2me | solution 1 for YmBhanotCreutz.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:43:21.118132+00:00
-- url     : https://prove2.me/submissions/6031cc38-4859-4299-8ccc-a8813835eef9

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
