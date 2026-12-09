-- Prove2me | solution 1 for PauliWeylQuantumRicci.hyperbolic_coeff_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:37:32.233671+00:00
-- url     : https://prove2.me/submissions/c4c2ff08-2994-4bcd-a640-c7c0ef1884ef

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_75.hex_47.Thm_PauliWeylQuantumRicci_pow9_gt_quad

open PauliWeylQuantumRicci

theorem solution (k : Nat) (hk : k ≥ 3) :
    9 ^ k + 24 * k > 32 * k * k + 1 := by
  have h := pow9_gt_quad k hk
  omega
