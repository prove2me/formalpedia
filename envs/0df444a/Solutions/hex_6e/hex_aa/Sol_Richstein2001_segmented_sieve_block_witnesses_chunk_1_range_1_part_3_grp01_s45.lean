-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s45
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T21:37:39.926078+00:00
-- url     : https://prove2.me/submissions/6fdfe0e6-7f09-4ae6-a83a-f577ea0bc4aa

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bf.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1101
import Theorems.hex_04.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1102
import Theorems.hex_8a.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1103
import Theorems.hex_a6.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1104
import Theorems.hex_cd.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1105
import Theorems.hex_86.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1106
import Theorems.hex_0b.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1107
import Theorems.hex_1d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1108
import Theorems.hex_24.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1109
import Theorems.hex_01.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1110
import Theorems.hex_6c.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1111
import Theorems.hex_50.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1112
import Theorems.hex_8b.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1113
import Theorems.hex_ba.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1114
import Theorems.hex_3e.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1115
import Theorems.hex_42.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1116
import Theorems.hex_33.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1117
import Theorems.hex_10.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1118
import Theorems.hex_75.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1119
import Theorems.hex_18.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1120
import Theorems.hex_33.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1121
import Theorems.hex_97.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1122
import Theorems.hex_3b.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1123
import Theorems.hex_6b.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1124
import Theorems.hex_06.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1125

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_s45` (blocks [52022000, 52022500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52022000 <= b) (hhi : b < 52022500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52022260 with h12 | h12
  · rcases Nat.lt_or_ge b 52022140 with h6 | h6
    · rcases Nat.lt_or_ge b 52022080 with h3 | h3
      · rcases Nat.lt_or_ge b 52022040 with h1 | h1
        · rcases Nat.lt_or_ge b 52022020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1101 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1102 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52022060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1103 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1104 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52022120 with h5 | h5
        · rcases Nat.lt_or_ge b 52022100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1105 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1106 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1107 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52022200 with h9 | h9
      · rcases Nat.lt_or_ge b 52022180 with h8 | h8
        · rcases Nat.lt_or_ge b 52022160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1108 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1109 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1110 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52022240 with h11 | h11
        · rcases Nat.lt_or_ge b 52022220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1111 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1112 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1113 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52022380 with h18 | h18
    · rcases Nat.lt_or_ge b 52022320 with h15 | h15
      · rcases Nat.lt_or_ge b 52022300 with h14 | h14
        · rcases Nat.lt_or_ge b 52022280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1114 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1115 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1116 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52022360 with h17 | h17
        · rcases Nat.lt_or_ge b 52022340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1117 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1118 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1119 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52022440 with h21 | h21
      · rcases Nat.lt_or_ge b 52022420 with h20 | h20
        · rcases Nat.lt_or_ge b 52022400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1120 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1121 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1122 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52022480 with h23 | h23
        · rcases Nat.lt_or_ge b 52022460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1123 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1124 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp01_k1125 b hb (by omega) (by omega)
