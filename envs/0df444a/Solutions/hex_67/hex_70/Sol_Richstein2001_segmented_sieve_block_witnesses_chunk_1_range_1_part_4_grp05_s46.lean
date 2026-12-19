-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T08:16:07.694228+00:00
-- url     : https://prove2.me/submissions/9b7d7041-4f85-4337-81ba-01505c9c5161

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_12.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1126
import Theorems.hex_f4.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1127
import Theorems.hex_8c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1128
import Theorems.hex_86.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1129
import Theorems.hex_5e.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1130
import Theorems.hex_68.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1131
import Theorems.hex_f8.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1132
import Theorems.hex_eb.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1133
import Theorems.hex_bd.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1134
import Theorems.hex_5e.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1135
import Theorems.hex_f6.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1136
import Theorems.hex_e9.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1137
import Theorems.hex_ca.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1138
import Theorems.hex_a9.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1139
import Theorems.hex_0e.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1140
import Theorems.hex_38.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1141
import Theorems.hex_b9.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1142
import Theorems.hex_6e.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1143
import Theorems.hex_13.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1144
import Theorems.hex_d6.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1145
import Theorems.hex_52.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1146
import Theorems.hex_1e.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1147
import Theorems.hex_eb.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1148
import Theorems.hex_12.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1149
import Theorems.hex_73.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1150

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_s46` (blocks [53182500, 53183000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53182500 <= b) (hhi : b < 53183000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53182760 with h12 | h12
  · rcases Nat.lt_or_ge b 53182640 with h6 | h6
    · rcases Nat.lt_or_ge b 53182580 with h3 | h3
      · rcases Nat.lt_or_ge b 53182540 with h1 | h1
        · rcases Nat.lt_or_ge b 53182520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1126 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1127 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53182560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1128 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1129 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53182620 with h5 | h5
        · rcases Nat.lt_or_ge b 53182600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1130 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1131 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1132 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53182700 with h9 | h9
      · rcases Nat.lt_or_ge b 53182680 with h8 | h8
        · rcases Nat.lt_or_ge b 53182660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1133 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1134 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1135 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53182740 with h11 | h11
        · rcases Nat.lt_or_ge b 53182720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1136 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1137 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1138 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53182880 with h18 | h18
    · rcases Nat.lt_or_ge b 53182820 with h15 | h15
      · rcases Nat.lt_or_ge b 53182800 with h14 | h14
        · rcases Nat.lt_or_ge b 53182780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1139 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1140 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1141 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53182860 with h17 | h17
        · rcases Nat.lt_or_ge b 53182840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1142 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1143 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1144 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53182940 with h21 | h21
      · rcases Nat.lt_or_ge b 53182920 with h20 | h20
        · rcases Nat.lt_or_ge b 53182900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1145 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1146 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1147 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53182980 with h23 | h23
        · rcases Nat.lt_or_ge b 53182960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1148 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1149 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp05_k1150 b hb (by omega) (by omega)
