-- Prove2me | solution 1 for Airr_9MBSZ3.ym223_strong_coupling_binding_factors_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:01:24.466814+00:00
-- url     : https://prove2.me/submissions/209bd107-af7f-4876-84aa-727ed816509d

import Theorems.hex_b2.hex_60.Thm_Airr_9MBSZ3_lt_add_succ_z

open Airr_9MBSZ3

theorem solution :
    -- SU(4) k=2: 2*4^2 / (4*3) = 32/12 = 8/3 > 1
    (32 * 3 = 12 * 8) ∧ (12 < 32) ∧
    -- SU(5) k=2: 5^2 / (5*4) = 25/20 = 5/4 > 1
    (25 * 4 = 20 * 5) ∧ (20 < 25) ∧
    -- SU(6) k=2: 6^2 / (6*5) = 36/30 = 6/5 > 1; k=3: 2*6^3 / (6*5*4) = 432/120 = 18/5 > 1
    (36 * 5 = 30 * 6) ∧ (432 * 5 = 120 * 18) ∧
    -- SU(8) k=4: 2*8^4 / (8*7*6*5) = 8192/1680 = 512/105 > 1
    (8192 * 105 = 1680 * 512) ∧ (1680 < 8192) :=
  ⟨rfl, lt_add_succ_z 12 19,
   rfl, lt_add_succ_z 20 4,
   rfl, rfl,
   rfl, lt_add_succ_z 1680 6511⟩
