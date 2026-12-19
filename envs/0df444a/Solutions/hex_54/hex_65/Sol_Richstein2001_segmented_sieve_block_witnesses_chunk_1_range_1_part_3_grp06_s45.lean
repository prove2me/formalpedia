-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s45
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T15:38:06.430398+00:00
-- url     : https://prove2.me/submissions/6948163e-a0df-49e7-950c-5b78b71e9f14

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_25.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1101
import Theorems.hex_5a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1102
import Theorems.hex_74.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1103
import Theorems.hex_a4.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1104
import Theorems.hex_52.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1105
import Theorems.hex_9b.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1106
import Theorems.hex_38.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1107
import Theorems.hex_77.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1108
import Theorems.hex_da.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1109
import Theorems.hex_67.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1110
import Theorems.hex_34.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1111
import Theorems.hex_4a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1112
import Theorems.hex_cd.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1113
import Theorems.hex_d6.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1114
import Theorems.hex_cf.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1115
import Theorems.hex_04.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1116
import Theorems.hex_aa.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1117
import Theorems.hex_93.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1118
import Theorems.hex_45.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1119
import Theorems.hex_39.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1120
import Theorems.hex_61.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1121
import Theorems.hex_da.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1122
import Theorems.hex_2e.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1123
import Theorems.hex_11.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1124
import Theorems.hex_e0.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1125

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_s45` (blocks [52222000, 52222500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52222000 <= b) (hhi : b < 52222500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52222260 with h12 | h12
  · rcases Nat.lt_or_ge b 52222140 with h6 | h6
    · rcases Nat.lt_or_ge b 52222080 with h3 | h3
      · rcases Nat.lt_or_ge b 52222040 with h1 | h1
        · rcases Nat.lt_or_ge b 52222020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1101 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1102 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52222060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1103 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1104 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52222120 with h5 | h5
        · rcases Nat.lt_or_ge b 52222100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1105 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1106 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1107 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52222200 with h9 | h9
      · rcases Nat.lt_or_ge b 52222180 with h8 | h8
        · rcases Nat.lt_or_ge b 52222160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1108 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1109 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1110 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52222240 with h11 | h11
        · rcases Nat.lt_or_ge b 52222220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1111 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1112 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1113 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52222380 with h18 | h18
    · rcases Nat.lt_or_ge b 52222320 with h15 | h15
      · rcases Nat.lt_or_ge b 52222300 with h14 | h14
        · rcases Nat.lt_or_ge b 52222280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1114 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1115 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1116 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52222360 with h17 | h17
        · rcases Nat.lt_or_ge b 52222340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1117 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1118 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1119 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52222440 with h21 | h21
      · rcases Nat.lt_or_ge b 52222420 with h20 | h20
        · rcases Nat.lt_or_ge b 52222400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1120 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1121 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1122 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52222480 with h23 | h23
        · rcases Nat.lt_or_ge b 52222460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1123 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1124 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp06_k1125 b hb (by omega) (by omega)
