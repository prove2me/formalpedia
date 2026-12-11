-- Prove2me | solution 1 for CoadjointFlagSync.beta_flag_real_term_negative_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T06:49:37.563976+00:00
-- url     : https://prove2.me/submissions/d7458be0-a0fa-4e5a-ab93-f3628973c8ba

import Definitions.hex_25.hex_e2.Def_CoadjointFlagSync_8A3965

open CoadjointFlagSync CoadjointFlagSync.ZSqrt5 ZSqrt5

theorem solution :
    4 * 1 * (1 * 1) + 4 * (1 - 2) * (2 : Int) = -4 ∧ (-4 : Int) < 0 :=
  ⟨by omega, by omega⟩
