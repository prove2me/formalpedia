-- Prove2me | solution 2 for SinkhornTropicalCore.spanning_tree_sandwich_strict_denominators
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:12:08.646702+00:00
-- url     : https://prove2.me/submissions/79448334-910b-4e9c-bf21-076f95a0528d

import Definitions.hex_35.hex_ce.Def_SinkhornTropicalCore_91CR4Z

open SinkhornTropicalCore

theorem solution (M k q d : Int)
    (hM : 0 < M) (hk : 0 < k) (hden : 0 < d) (hq : 0 ≤ q) :
    (d - q) * M < d * (M + k) := by
  have h1 : (d - q) * M ≤ d * M := Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt hM)
  have h2 : d * M < d * (M + k) := by
    rw [Int.mul_add]
    have hdk : 0 < d * k := Int.mul_pos hden hk
    omega
  exact Int.lt_of_le_of_lt h1 h2
