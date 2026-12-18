-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s48
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T09:03:10.540886+00:00
-- url     : https://prove2.me/submissions/8f6d7264-08b5-487f-b51a-1cc113e90946

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1176
import Theorems.hex_7b.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1177
import Theorems.hex_a8.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1178
import Theorems.hex_bc.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1179
import Theorems.hex_1d.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1180
import Theorems.hex_e2.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1181
import Theorems.hex_57.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1182
import Theorems.hex_85.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1183
import Theorems.hex_5d.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1184
import Theorems.hex_49.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1185
import Theorems.hex_ef.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1186
import Theorems.hex_4f.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1187
import Theorems.hex_00.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1188
import Theorems.hex_9f.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1189
import Theorems.hex_9d.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1190
import Theorems.hex_f2.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1191
import Theorems.hex_43.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1192
import Theorems.hex_24.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1193
import Theorems.hex_f6.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1194
import Theorems.hex_fc.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1195
import Theorems.hex_18.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1196
import Theorems.hex_d9.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1197
import Theorems.hex_37.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1198
import Theorems.hex_85.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1199
import Theorems.hex_07.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_s48` (blocks [52383500, 52384000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52383500 <= b) (hhi : b < 52384000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52383760 with h12 | h12
  · rcases Nat.lt_or_ge b 52383640 with h6 | h6
    · rcases Nat.lt_or_ge b 52383580 with h3 | h3
      · rcases Nat.lt_or_ge b 52383540 with h1 | h1
        · rcases Nat.lt_or_ge b 52383520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1176 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1177 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52383560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1178 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1179 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52383620 with h5 | h5
        · rcases Nat.lt_or_ge b 52383600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1180 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1181 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1182 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52383700 with h9 | h9
      · rcases Nat.lt_or_ge b 52383680 with h8 | h8
        · rcases Nat.lt_or_ge b 52383660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1183 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1184 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1185 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52383740 with h11 | h11
        · rcases Nat.lt_or_ge b 52383720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1186 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1187 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1188 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52383880 with h18 | h18
    · rcases Nat.lt_or_ge b 52383820 with h15 | h15
      · rcases Nat.lt_or_ge b 52383800 with h14 | h14
        · rcases Nat.lt_or_ge b 52383780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1189 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1190 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1191 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52383860 with h17 | h17
        · rcases Nat.lt_or_ge b 52383840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1192 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1193 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1194 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52383940 with h21 | h21
      · rcases Nat.lt_or_ge b 52383920 with h20 | h20
        · rcases Nat.lt_or_ge b 52383900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1195 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1196 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1197 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52383980 with h23 | h23
        · rcases Nat.lt_or_ge b 52383960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1198 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1199 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp10_k1200 b hb (by omega) (by omega)
