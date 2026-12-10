-- Prove2me | solution 1 for YmBhanotCreutz.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:43:55.39559+00:00
-- url     : https://prove2.me/submissions/9965570e-44a9-4a0f-9b65-ab5f626db6d9

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_0d.hex_c9.Thm_YmBhanotCreutz_mul_zero_pure
import Theorems.hex_35.hex_5c.Thm_YmBhanotCreutz_succ_mul_pure
import Theorems.hex_6f.hex_1e.Thm_YmBhanotCreutz_zero_mul_pure

open YmBhanotCreutz

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => rw [mul_zero_pure, zero_mul_pure]
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    rw [succ_mul_pure, ih]
