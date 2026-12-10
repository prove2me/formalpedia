-- Prove2me | solution 1 for YmBhanotCreutz.axial_transverse_fraction_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:45:41.414197+00:00
-- url     : https://prove2.me/submissions/c59d947d-6777-472c-817f-a3726da564b9

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_d7.hex_37.Thm_YmBhanotCreutz_add_comm_pure
import Theorems.hex_41.hex_41.Thm_YmBhanotCreutz_add_mul_pure

open YmBhanotCreutz

theorem solution (n : Nat) :
    2 * (n + 1) + n * (n + 1) = (n + 2) * (n + 1) := by
  rw [← add_mul_pure 2 n (n + 1), add_comm_pure 2 n]
