-- Prove2me | solution 1 for sudoku16_xor_84_weight_case_59_every_initial_clause_has_a_physical_source
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:24:54.403399+00:00
-- url     : https://prove2.me/submissions/160ea845-2c0e-4d3b-a60a-a9eb85266768

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied
import Theorems.hex_fa.hex_0b.Thm_sudoku16_xor_84_weight_case_59_physical_sources_0_2047
import Theorems.hex_08.hex_ba.Thm_sudoku16_xor_84_weight_case_59_physical_sources_10240_12287
import Theorems.hex_5e.hex_d4.Thm_sudoku16_xor_84_weight_case_59_physical_sources_12288_14335
import Theorems.hex_44.hex_be.Thm_sudoku16_xor_84_weight_case_59_physical_sources_14336_16383
import Theorems.hex_f8.hex_ae.Thm_sudoku16_xor_84_weight_case_59_physical_sources_16384_18431
import Theorems.hex_5a.hex_ad.Thm_sudoku16_xor_84_weight_case_59_physical_sources_18432_20479
import Theorems.hex_25.hex_0e.Thm_sudoku16_xor_84_weight_case_59_physical_sources_20480_21015
import Theorems.hex_12.hex_00.Thm_sudoku16_xor_84_weight_case_59_physical_sources_2048_4095
import Theorems.hex_4c.hex_d1.Thm_sudoku16_xor_84_weight_case_59_physical_sources_4096_6143
import Theorems.hex_67.hex_c4.Thm_sudoku16_xor_84_weight_case_59_physical_sources_6144_8191
import Theorems.hex_3c.hex_24.Thm_sudoku16_xor_84_weight_case_59_physical_sources_8192_10239
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem solution (j : Nat) (high : j<21016) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by
  by_cases cut : j<10240
  ·
    by_cases cut : j<4096
    ·
      by_cases cut : j<2048
      ·
        exact sudoku16_xor_84_weight_case_59_physical_sources_0_2047 j (by omega) (by omega)
      ·
        exact sudoku16_xor_84_weight_case_59_physical_sources_2048_4095 j (by omega) (by omega)
    ·
      by_cases cut : j<6144
      ·
        exact sudoku16_xor_84_weight_case_59_physical_sources_4096_6143 j (by omega) (by omega)
      ·
        by_cases cut : j<8192
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_6144_8191 j (by omega) (by omega)
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_8192_10239 j (by omega) (by omega)
  ·
    by_cases cut : j<16384
    ·
      by_cases cut : j<12288
      ·
        exact sudoku16_xor_84_weight_case_59_physical_sources_10240_12287 j (by omega) (by omega)
      ·
        by_cases cut : j<14336
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_12288_14335 j (by omega) (by omega)
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_14336_16383 j (by omega) (by omega)
    ·
      by_cases cut : j<18432
      ·
        exact sudoku16_xor_84_weight_case_59_physical_sources_16384_18431 j (by omega) (by omega)
      ·
        by_cases cut : j<20480
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_18432_20479 j (by omega) (by omega)
        ·
          exact sudoku16_xor_84_weight_case_59_physical_sources_20480_21015 j (by omega) (by omega)
#print axioms solution
