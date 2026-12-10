-- Prove2me | solution 1 for YmBhanotCreutz.mul_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:44:28.762523+00:00
-- url     : https://prove2.me/submissions/0c1abc97-9f16-42a1-9739-5a85480b1162

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC
import Theorems.hex_41.hex_41.Thm_YmBhanotCreutz_add_mul_pure
import Theorems.hex_6f.hex_d0.Thm_YmBhanotCreutz_mul_comm_pure

open YmBhanotCreutz

theorem solution (a b c : Nat) : a * (b + c) = a * b + a * c := by
  rw [mul_comm_pure a (b + c), add_mul_pure, mul_comm_pure b a, mul_comm_pure c a]
