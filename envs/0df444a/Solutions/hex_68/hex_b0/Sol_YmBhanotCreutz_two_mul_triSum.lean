-- Prove2me | solution 1 for YmBhanotCreutz.two_mul_triSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:45:19.325763+00:00
-- url     : https://prove2.me/submissions/bd698a29-51d9-4716-a5c1-382bd930063a

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_41.hex_41.Thm_YmBhanotCreutz_add_mul_pure
import Theorems.hex_53.hex_95.Thm_YmBhanotCreutz_mul_add_pure
import Theorems.hex_6f.hex_d0.Thm_YmBhanotCreutz_mul_comm_pure

open YmBhanotCreutz

theorem solution (n : Nat) : 2 * triSum n = (n + 1) * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change 2 * (triSum k + (k + 1)) = (k + 2) * (k + 1)
    rw [mul_add_pure 2 (triSum k) (k + 1), ih]
    rw [mul_comm_pure (k + 1) k, ← add_mul_pure k 2 (k + 1)]
