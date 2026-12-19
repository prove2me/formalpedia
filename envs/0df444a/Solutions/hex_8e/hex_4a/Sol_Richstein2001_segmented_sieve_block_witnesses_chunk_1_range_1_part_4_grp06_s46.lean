-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T09:39:23.461356+00:00
-- url     : https://prove2.me/submissions/1d909790-3a26-4a59-9187-d4cef0e3dfb7

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_36.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1126
import Theorems.hex_c2.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1127
import Theorems.hex_d9.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1128
import Theorems.hex_eb.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1129
import Theorems.hex_ce.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1130
import Theorems.hex_b0.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1131
import Theorems.hex_ec.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1132
import Theorems.hex_ea.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1133
import Theorems.hex_fd.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1134
import Theorems.hex_23.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1135
import Theorems.hex_f3.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1136
import Theorems.hex_d5.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1137
import Theorems.hex_69.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1138
import Theorems.hex_73.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1139
import Theorems.hex_83.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1140
import Theorems.hex_07.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1141
import Theorems.hex_95.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1142
import Theorems.hex_e1.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1143
import Theorems.hex_8b.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1144
import Theorems.hex_db.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1145
import Theorems.hex_f3.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1146
import Theorems.hex_8e.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1147
import Theorems.hex_c2.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1148
import Theorems.hex_07.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1149
import Theorems.hex_6e.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_s46` (blocks [53222500, 53223000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53222500 <= b) (hhi : b < 53223000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53222760 with h12 | h12
  · rcases Nat.lt_or_ge b 53222640 with h6 | h6
    · rcases Nat.lt_or_ge b 53222580 with h3 | h3
      · rcases Nat.lt_or_ge b 53222540 with h1 | h1
        · rcases Nat.lt_or_ge b 53222520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53222560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53222620 with h5 | h5
        · rcases Nat.lt_or_ge b 53222600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53222700 with h9 | h9
      · rcases Nat.lt_or_ge b 53222680 with h8 | h8
        · rcases Nat.lt_or_ge b 53222660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53222740 with h11 | h11
        · rcases Nat.lt_or_ge b 53222720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53222880 with h18 | h18
    · rcases Nat.lt_or_ge b 53222820 with h15 | h15
      · rcases Nat.lt_or_ge b 53222800 with h14 | h14
        · rcases Nat.lt_or_ge b 53222780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53222860 with h17 | h17
        · rcases Nat.lt_or_ge b 53222840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53222940 with h21 | h21
      · rcases Nat.lt_or_ge b 53222920 with h20 | h20
        · rcases Nat.lt_or_ge b 53222900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53222980 with h23 | h23
        · rcases Nat.lt_or_ge b 53222960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp06_k1150 b hb (by omega) (by omega)
