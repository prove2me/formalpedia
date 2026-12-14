-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s26
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T18:56:15.679272+00:00
-- url     : https://prove2.me/submissions/364651d3-7480-4871-91e0-36ec19884787

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_9e.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1251
import Theorems.hex_34.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1252
import Theorems.hex_18.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1253
import Theorems.hex_63.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1254
import Theorems.hex_4e.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1255
import Theorems.hex_a7.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1256
import Theorems.hex_8e.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1257
import Theorems.hex_91.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1258
import Theorems.hex_05.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1259
import Theorems.hex_f2.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1260
import Theorems.hex_29.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1261
import Theorems.hex_0c.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1262
import Theorems.hex_fd.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1263
import Theorems.hex_7f.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1264
import Theorems.hex_74.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1265
import Theorems.hex_05.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1266
import Theorems.hex_a8.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1267
import Theorems.hex_c1.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1268
import Theorems.hex_5c.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1269
import Theorems.hex_83.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1270
import Theorems.hex_b8.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1271
import Theorems.hex_d8.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1272
import Theorems.hex_14.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1273
import Theorems.hex_34.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1274
import Theorems.hex_71.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1275
import Theorems.hex_d5.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1276
import Theorems.hex_2c.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1277
import Theorems.hex_da.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1278
import Theorems.hex_2f.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1279
import Theorems.hex_7a.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1280
import Theorems.hex_76.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1281
import Theorems.hex_e1.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1282
import Theorems.hex_a3.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1283
import Theorems.hex_2c.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1284
import Theorems.hex_f9.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1285
import Theorems.hex_ea.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1286
import Theorems.hex_56.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1287
import Theorems.hex_81.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1288
import Theorems.hex_6c.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1289
import Theorems.hex_8d.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1290
import Theorems.hex_d6.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1291
import Theorems.hex_0d.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1292
import Theorems.hex_da.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1293
import Theorems.hex_c3.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1294
import Theorems.hex_f9.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1295
import Theorems.hex_01.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1296
import Theorems.hex_64.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1297
import Theorems.hex_ef.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1298
import Theorems.hex_a4.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1299
import Theorems.hex_36.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_s26` (blocks [51892500, 51893000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51892500 <= b) (hhi : b < 51893000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51892750 with h24 | h24
  · rcases Nat.lt_or_ge b 51892630 with h12 | h12
    · rcases Nat.lt_or_ge b 51892570 with h6 | h6
      · rcases Nat.lt_or_ge b 51892540 with h3 | h3
        · rcases Nat.lt_or_ge b 51892520 with h1 | h1
          · rcases Nat.lt_or_ge b 51892510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51892530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892560 with h5 | h5
          · rcases Nat.lt_or_ge b 51892550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51892600 with h9 | h9
        · rcases Nat.lt_or_ge b 51892590 with h8 | h8
          · rcases Nat.lt_or_ge b 51892580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892620 with h11 | h11
          · rcases Nat.lt_or_ge b 51892610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51892690 with h18 | h18
      · rcases Nat.lt_or_ge b 51892660 with h15 | h15
        · rcases Nat.lt_or_ge b 51892650 with h14 | h14
          · rcases Nat.lt_or_ge b 51892640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892680 with h17 | h17
          · rcases Nat.lt_or_ge b 51892670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51892720 with h21 | h21
        · rcases Nat.lt_or_ge b 51892710 with h20 | h20
          · rcases Nat.lt_or_ge b 51892700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892740 with h23 | h23
          · rcases Nat.lt_or_ge b 51892730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51892880 with h37 | h37
    · rcases Nat.lt_or_ge b 51892820 with h31 | h31
      · rcases Nat.lt_or_ge b 51892790 with h28 | h28
        · rcases Nat.lt_or_ge b 51892770 with h26 | h26
          · rcases Nat.lt_or_ge b 51892760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51892780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892810 with h30 | h30
          · rcases Nat.lt_or_ge b 51892800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51892850 with h34 | h34
        · rcases Nat.lt_or_ge b 51892840 with h33 | h33
          · rcases Nat.lt_or_ge b 51892830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892870 with h36 | h36
          · rcases Nat.lt_or_ge b 51892860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51892940 with h43 | h43
      · rcases Nat.lt_or_ge b 51892910 with h40 | h40
        · rcases Nat.lt_or_ge b 51892900 with h39 | h39
          · rcases Nat.lt_or_ge b 51892890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892930 with h42 | h42
          · rcases Nat.lt_or_ge b 51892920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51892970 with h46 | h46
        · rcases Nat.lt_or_ge b 51892960 with h45 | h45
          · rcases Nat.lt_or_ge b 51892950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51892990 with h48 | h48
          · rcases Nat.lt_or_ge b 51892980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp23_k1300 b hb (by omega) (by omega)
