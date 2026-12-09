-- Prove2me | solution 2 for YM202.thm5_casimir_spectral_gap_su4_to_su11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:23:32.878096+00:00
-- url     : https://prove2.me/submissions/580fd2df-011e-44db-9056-c55fff814e47

import Theorems.hex_a0.hex_1e.Thm_YM202_lt_of_add_witness

open YM202

theorem solution :
    (4 * 4 - 1) < 2 * 5 * 2 ∧
    (5 * 5 - 1) < 2 * 6 * 3 ∧
    (6 * 6 - 1) < 2 * 7 * 4 ∧
    (7 * 7 - 1) < 2 * 8 * 5 ∧
    (8 * 8 - 1) < 2 * 9 * 6 ∧
    (9 * 9 - 1) < 2 * 10 * 7 ∧
    (10 * 10 - 1) < 2 * 11 * 8 ∧
    (11 * 11 - 1) < 2 * 12 * 9 := by
  refine ⟨lt_of_add_witness _ _ 4 rfl, lt_of_add_witness _ _ 11 rfl,
          lt_of_add_witness _ _ 20 rfl, lt_of_add_witness _ _ 31 rfl,
          lt_of_add_witness _ _ 44 rfl, lt_of_add_witness _ _ 59 rfl,
          lt_of_add_witness _ _ 76 rfl, lt_of_add_witness _ _ 95 rfl⟩
