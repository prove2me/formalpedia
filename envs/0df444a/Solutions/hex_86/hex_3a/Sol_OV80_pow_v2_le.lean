-- Prove2me | solution 1 for OV80.pow_v2_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:18:17.54502+00:00
-- url     : https://prove2.me/submissions/2eaf5cee-33dd-4f11-b571-a629d95121ee

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_ed.hex_14.Thm_OV80_pow_v2_dvd

open OV80

theorem solution (n : Nat) (hn : n > 0) : 2 ^ v2 n ≤ n :=
  Nat.le_of_dvd hn (pow_v2_dvd n hn)
