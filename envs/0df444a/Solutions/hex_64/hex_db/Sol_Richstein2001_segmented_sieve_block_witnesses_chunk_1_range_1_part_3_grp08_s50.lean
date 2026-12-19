-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T05:12:00.225486+00:00
-- url     : https://prove2.me/submissions/e3704f3a-138c-45b1-a377-155c3fb3719e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4d.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1226
import Theorems.hex_86.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1227
import Theorems.hex_85.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1228
import Theorems.hex_5a.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1229
import Theorems.hex_3c.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1230
import Theorems.hex_01.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1231
import Theorems.hex_0a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1232
import Theorems.hex_7f.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1233
import Theorems.hex_30.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1234
import Theorems.hex_f1.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1235
import Theorems.hex_70.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1236
import Theorems.hex_1f.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1237
import Theorems.hex_35.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1238
import Theorems.hex_84.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1239
import Theorems.hex_b9.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1240
import Theorems.hex_53.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1241
import Theorems.hex_a4.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1242
import Theorems.hex_b9.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1243
import Theorems.hex_ec.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1244
import Theorems.hex_ea.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1245
import Theorems.hex_1f.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1246
import Theorems.hex_6c.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1247
import Theorems.hex_75.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1248
import Theorems.hex_a1.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1249
import Theorems.hex_34.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1250

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s50` (blocks [52304500, 52305000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52304500 <= b) (hhi : b < 52305000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52304760 with h12 | h12
  · rcases Nat.lt_or_ge b 52304640 with h6 | h6
    · rcases Nat.lt_or_ge b 52304580 with h3 | h3
      · rcases Nat.lt_or_ge b 52304540 with h1 | h1
        · rcases Nat.lt_or_ge b 52304520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1226 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1227 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52304560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1228 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1229 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52304620 with h5 | h5
        · rcases Nat.lt_or_ge b 52304600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1230 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1231 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1232 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52304700 with h9 | h9
      · rcases Nat.lt_or_ge b 52304680 with h8 | h8
        · rcases Nat.lt_or_ge b 52304660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1233 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1234 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1235 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52304740 with h11 | h11
        · rcases Nat.lt_or_ge b 52304720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1236 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1237 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1238 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52304880 with h18 | h18
    · rcases Nat.lt_or_ge b 52304820 with h15 | h15
      · rcases Nat.lt_or_ge b 52304800 with h14 | h14
        · rcases Nat.lt_or_ge b 52304780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1239 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1240 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1241 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52304860 with h17 | h17
        · rcases Nat.lt_or_ge b 52304840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1242 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1243 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1244 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52304940 with h21 | h21
      · rcases Nat.lt_or_ge b 52304920 with h20 | h20
        · rcases Nat.lt_or_ge b 52304900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1245 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1246 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1247 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52304980 with h23 | h23
        · rcases Nat.lt_or_ge b 52304960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1248 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1249 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1250 b hb (by omega) (by omega)
