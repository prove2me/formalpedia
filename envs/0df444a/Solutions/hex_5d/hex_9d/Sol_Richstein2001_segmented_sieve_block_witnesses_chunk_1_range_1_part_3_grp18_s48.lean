-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s48
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T07:41:02.636487+00:00
-- url     : https://prove2.me/submissions/dc5f1e1b-facc-4d73-b168-c281f90b95e6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c6.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1176
import Theorems.hex_bf.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1177
import Theorems.hex_f7.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1178
import Theorems.hex_23.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1179
import Theorems.hex_c6.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1180
import Theorems.hex_21.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1181
import Theorems.hex_9f.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1182
import Theorems.hex_a7.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1183
import Theorems.hex_db.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1184
import Theorems.hex_e2.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1185
import Theorems.hex_ed.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1186
import Theorems.hex_d7.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1187
import Theorems.hex_fd.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1188
import Theorems.hex_9e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1189
import Theorems.hex_04.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1190
import Theorems.hex_33.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1191
import Theorems.hex_d8.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1192
import Theorems.hex_b8.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1193
import Theorems.hex_b0.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1194
import Theorems.hex_6e.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1195
import Theorems.hex_2e.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1196
import Theorems.hex_1c.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1197
import Theorems.hex_36.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1198
import Theorems.hex_ba.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1199
import Theorems.hex_22.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_s48` (blocks [52703500, 52704000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52703500 <= b) (hhi : b < 52704000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52703760 with h12 | h12
  · rcases Nat.lt_or_ge b 52703640 with h6 | h6
    · rcases Nat.lt_or_ge b 52703580 with h3 | h3
      · rcases Nat.lt_or_ge b 52703540 with h1 | h1
        · rcases Nat.lt_or_ge b 52703520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1176 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1177 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52703560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1178 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1179 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52703620 with h5 | h5
        · rcases Nat.lt_or_ge b 52703600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1180 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1181 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1182 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52703700 with h9 | h9
      · rcases Nat.lt_or_ge b 52703680 with h8 | h8
        · rcases Nat.lt_or_ge b 52703660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1183 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1184 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1185 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52703740 with h11 | h11
        · rcases Nat.lt_or_ge b 52703720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1186 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1187 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1188 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52703880 with h18 | h18
    · rcases Nat.lt_or_ge b 52703820 with h15 | h15
      · rcases Nat.lt_or_ge b 52703800 with h14 | h14
        · rcases Nat.lt_or_ge b 52703780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1189 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1190 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1191 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52703860 with h17 | h17
        · rcases Nat.lt_or_ge b 52703840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1192 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1193 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1194 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52703940 with h21 | h21
      · rcases Nat.lt_or_ge b 52703920 with h20 | h20
        · rcases Nat.lt_or_ge b 52703900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1195 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1196 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1197 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52703980 with h23 | h23
        · rcases Nat.lt_or_ge b 52703960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1198 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1199 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp18_k1200 b hb (by omega) (by omega)
