-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s49
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:17:16.637721+00:00
-- url     : https://prove2.me/submissions/583129b8-2151-4b8f-ab40-a5dfc94872bc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2d.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1201
import Theorems.hex_8f.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1202
import Theorems.hex_cb.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1203
import Theorems.hex_05.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1204
import Theorems.hex_4b.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1205
import Theorems.hex_9e.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1206
import Theorems.hex_e2.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1207
import Theorems.hex_51.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1208
import Theorems.hex_6f.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1209
import Theorems.hex_86.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1210
import Theorems.hex_89.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1211
import Theorems.hex_85.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1212
import Theorems.hex_58.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1213
import Theorems.hex_f9.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1214
import Theorems.hex_02.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1215
import Theorems.hex_37.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1216
import Theorems.hex_67.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1217
import Theorems.hex_92.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1218
import Theorems.hex_bc.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1219
import Theorems.hex_66.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1220
import Theorems.hex_28.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1221
import Theorems.hex_f3.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1222
import Theorems.hex_b7.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1223
import Theorems.hex_13.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1224
import Theorems.hex_e6.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1225

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_s49` (blocks [52904000, 52904500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52904000 <= b) (hhi : b < 52904500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52904260 with h12 | h12
  · rcases Nat.lt_or_ge b 52904140 with h6 | h6
    · rcases Nat.lt_or_ge b 52904080 with h3 | h3
      · rcases Nat.lt_or_ge b 52904040 with h1 | h1
        · rcases Nat.lt_or_ge b 52904020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1201 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1202 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52904060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1203 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1204 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52904120 with h5 | h5
        · rcases Nat.lt_or_ge b 52904100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1205 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1206 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1207 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52904200 with h9 | h9
      · rcases Nat.lt_or_ge b 52904180 with h8 | h8
        · rcases Nat.lt_or_ge b 52904160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1208 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1209 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1210 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52904240 with h11 | h11
        · rcases Nat.lt_or_ge b 52904220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1211 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1212 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1213 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52904380 with h18 | h18
    · rcases Nat.lt_or_ge b 52904320 with h15 | h15
      · rcases Nat.lt_or_ge b 52904300 with h14 | h14
        · rcases Nat.lt_or_ge b 52904280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1214 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1215 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1216 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52904360 with h17 | h17
        · rcases Nat.lt_or_ge b 52904340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1217 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1218 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1219 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52904440 with h21 | h21
      · rcases Nat.lt_or_ge b 52904420 with h20 | h20
        · rcases Nat.lt_or_ge b 52904400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1220 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1221 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1222 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52904480 with h23 | h23
        · rcases Nat.lt_or_ge b 52904460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1223 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1224 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp23_v2_k1225 b hb (by omega) (by omega)
