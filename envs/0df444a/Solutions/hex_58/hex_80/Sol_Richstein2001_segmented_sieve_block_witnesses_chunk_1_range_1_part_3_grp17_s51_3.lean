-- Prove2me | solution 3 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s51
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T17:17:09.634934+00:00
-- url     : https://prove2.me/submissions/53b8a1dc-7202-441d-805f-6c6db2ce0544

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_73.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1251
import Theorems.hex_96.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1252
import Theorems.hex_55.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1253
import Theorems.hex_b2.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1254
import Theorems.hex_05.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1255
import Theorems.hex_02.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1256
import Theorems.hex_8f.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1257
import Theorems.hex_5b.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1258
import Theorems.hex_68.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1259
import Theorems.hex_ba.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1260
import Theorems.hex_0d.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1261
import Theorems.hex_ac.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1262
import Theorems.hex_6a.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1263
import Theorems.hex_db.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1264
import Theorems.hex_b7.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1265
import Theorems.hex_49.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1266
import Theorems.hex_57.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1267
import Theorems.hex_cf.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1268
import Theorems.hex_6b.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1269
import Theorems.hex_7e.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1270
import Theorems.hex_53.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1271
import Theorems.hex_c8.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1272
import Theorems.hex_b9.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1273
import Theorems.hex_4a.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1274
import Theorems.hex_26.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1275

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_s51` (blocks [52665000, 52665500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52665000 <= b) (hhi : b < 52665500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52665260 with h12 | h12
  · rcases Nat.lt_or_ge b 52665140 with h6 | h6
    · rcases Nat.lt_or_ge b 52665080 with h3 | h3
      · rcases Nat.lt_or_ge b 52665040 with h1 | h1
        · rcases Nat.lt_or_ge b 52665020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1251 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1252 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52665060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1253 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1254 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52665120 with h5 | h5
        · rcases Nat.lt_or_ge b 52665100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1255 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1256 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1257 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52665200 with h9 | h9
      · rcases Nat.lt_or_ge b 52665180 with h8 | h8
        · rcases Nat.lt_or_ge b 52665160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1258 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1259 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1260 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52665240 with h11 | h11
        · rcases Nat.lt_or_ge b 52665220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1261 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1262 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1263 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52665380 with h18 | h18
    · rcases Nat.lt_or_ge b 52665320 with h15 | h15
      · rcases Nat.lt_or_ge b 52665300 with h14 | h14
        · rcases Nat.lt_or_ge b 52665280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1264 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1265 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1266 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52665360 with h17 | h17
        · rcases Nat.lt_or_ge b 52665340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1267 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1268 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1269 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52665440 with h21 | h21
      · rcases Nat.lt_or_ge b 52665420 with h20 | h20
        · rcases Nat.lt_or_ge b 52665400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1270 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1271 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1272 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52665480 with h23 | h23
        · rcases Nat.lt_or_ge b 52665460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1273 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1274 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp17_k1275 b hb (by omega) (by omega)
