-- Prove2me | solution 1 for ImmanantHermiteWronskian.thm22_nonvertical_column_gap_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:37:43.008788+00:00
-- url     : https://prove2.me/submissions/72214540-28cd-458d-b9ab-888f8ebc3c38

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG
import Theorems.hex_c3.hex_78.Thm_ImmanantHermiteWronskian_thm21_alternating_column_gap_exact

open ImmanantHermiteWronskian

theorem solution (c1 c2 : Nat) (rest : List Nat) (hc2 : 1 ≤ c2) :
    altSignedSum (c1 :: c2 :: rest) + 2 ≤ (listSum (c1 :: c2 :: rest) : Int) := by
  have h := thm21_alternating_column_gap_exact (c1 :: c2 :: rest)
  dsimp [evenPosSum] at h
  omega
