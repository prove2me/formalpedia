-- Prove2me | solution 1 for YmBhanotCreutz.plaquette_bfs_arity_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:45:02.501563+00:00
-- url     : https://prove2.me/submissions/295d8040-45dc-4faf-8a45-3a7a81af0fd6

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_ce.hex_8b.Thm_YmBhanotCreutz_add_assoc_pure
import Theorems.hex_41.hex_41.Thm_YmBhanotCreutz_add_mul_pure
import Theorems.hex_53.hex_95.Thm_YmBhanotCreutz_mul_add_pure
import Theorems.hex_ca.hex_16.Thm_YmBhanotCreutz_mul_assoc_pure

open YmBhanotCreutz

theorem solution (m : Nat) :
    2 * m + 3 * (2 * m + 1) = 8 * m + 3 := by
  rw [mul_add_pure 3 (2 * m) 1]
  have h1 : 3 * (2 * m) = 6 * m := by
    rw [← mul_assoc_pure 3 2 m]
  rw [h1]
  rw [← add_assoc_pure (2 * m) (6 * m) (3 * 1)]
  rw [← add_mul_pure 2 6 m]
