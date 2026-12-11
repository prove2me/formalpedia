-- Prove2me | solution 1 for OV80.lt_of_pow2_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:17:26.923595+00:00
-- url     : https://prove2.me/submissions/7a57e9c0-b36a-4dda-9a0c-04f49444b70b

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_61.hex_69.Thm_OV80_pow2_lt_of_lt

open OV80

theorem solution {a b : Nat} (h : 2 ^ a < 2 ^ b) : a < b := by
  if hlt : a < b then
    exact hlt
  else if heq : a = b then
    subst heq; omega
  else
    have hgt : 2 ^ b < 2 ^ a := pow2_lt_of_lt (by omega)
    omega
