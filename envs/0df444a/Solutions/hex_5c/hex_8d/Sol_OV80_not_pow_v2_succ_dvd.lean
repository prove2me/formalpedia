-- Prove2me | solution 1 for OV80.not_pow_v2_succ_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:19:08.05813+00:00
-- url     : https://prove2.me/submissions/3717e636-813e-4369-ac62-9ece454c24f1

import Definitions.hex_fa.hex_ea.Def_OV80_HypercubePST_9ZB9EM
import Theorems.hex_5c.hex_e4.Thm_OV80_not_pow_v2Aux_succ_dvd

open OV80

theorem solution (n : Nat) (hn : n > 0) : ¬ ((2 ^ (v2 n + 1)) ∣ n) :=
  not_pow_v2Aux_succ_dvd n n hn (Nat.le_refl n)
