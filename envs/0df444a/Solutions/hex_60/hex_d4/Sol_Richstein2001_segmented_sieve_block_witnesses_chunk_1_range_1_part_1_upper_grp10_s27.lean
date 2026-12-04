-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s27
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-04T16:17:05.621599+00:00
-- url     : https://prove2.me/submissions/a1c22d0f-28c5-421b-9a78-14ed1f93873e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bb.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1301
import Theorems.hex_0c.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1302
import Theorems.hex_2e.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1303
import Theorems.hex_7d.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1304
import Theorems.hex_d8.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1305
import Theorems.hex_fa.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1306
import Theorems.hex_41.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1307
import Theorems.hex_2a.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1308
import Theorems.hex_b7.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1309
import Theorems.hex_56.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1310
import Theorems.hex_d3.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1311
import Theorems.hex_36.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1312
import Theorems.hex_7c.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1313
import Theorems.hex_96.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1314
import Theorems.hex_4d.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1315
import Theorems.hex_48.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1316
import Theorems.hex_c6.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1317
import Theorems.hex_08.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1318
import Theorems.hex_31.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1319
import Theorems.hex_4b.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1320
import Theorems.hex_ef.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1321
import Theorems.hex_0c.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1322
import Theorems.hex_4a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1323
import Theorems.hex_bb.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1324
import Theorems.hex_75.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1325
import Theorems.hex_a1.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1326
import Theorems.hex_09.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1327
import Theorems.hex_6a.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1328
import Theorems.hex_6e.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1329
import Theorems.hex_9e.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1330
import Theorems.hex_b8.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1331
import Theorems.hex_f1.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1332
import Theorems.hex_cd.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1333
import Theorems.hex_94.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1334
import Theorems.hex_31.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1335
import Theorems.hex_2b.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1336
import Theorems.hex_9f.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1337
import Theorems.hex_c0.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1338
import Theorems.hex_1a.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1339
import Theorems.hex_7b.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1340
import Theorems.hex_7a.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1341
import Theorems.hex_5f.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1342
import Theorems.hex_f2.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1343
import Theorems.hex_ea.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1344
import Theorems.hex_24.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1345
import Theorems.hex_f0.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1346
import Theorems.hex_ba.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1347
import Theorems.hex_99.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1348
import Theorems.hex_48.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1349
import Theorems.hex_6e.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_s27` (blocks [50468500, 50469000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50468500 <= b) (hhi : b < 50469000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50468750 with h24 | h24
  · rcases Nat.lt_or_ge b 50468630 with h12 | h12
    · rcases Nat.lt_or_ge b 50468570 with h6 | h6
      · rcases Nat.lt_or_ge b 50468540 with h3 | h3
        · rcases Nat.lt_or_ge b 50468520 with h1 | h1
          · rcases Nat.lt_or_ge b 50468510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1301 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1302 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50468530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1303 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1304 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468560 with h5 | h5
          · rcases Nat.lt_or_ge b 50468550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1305 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1306 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1307 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50468600 with h9 | h9
        · rcases Nat.lt_or_ge b 50468590 with h8 | h8
          · rcases Nat.lt_or_ge b 50468580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1308 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1309 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1310 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468620 with h11 | h11
          · rcases Nat.lt_or_ge b 50468610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1311 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1312 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1313 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50468690 with h18 | h18
      · rcases Nat.lt_or_ge b 50468660 with h15 | h15
        · rcases Nat.lt_or_ge b 50468650 with h14 | h14
          · rcases Nat.lt_or_ge b 50468640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1314 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1315 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1316 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468680 with h17 | h17
          · rcases Nat.lt_or_ge b 50468670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1317 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1318 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1319 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50468720 with h21 | h21
        · rcases Nat.lt_or_ge b 50468710 with h20 | h20
          · rcases Nat.lt_or_ge b 50468700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1320 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468740 with h23 | h23
          · rcases Nat.lt_or_ge b 50468730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1323 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1324 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1325 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50468880 with h37 | h37
    · rcases Nat.lt_or_ge b 50468820 with h31 | h31
      · rcases Nat.lt_or_ge b 50468790 with h28 | h28
        · rcases Nat.lt_or_ge b 50468770 with h26 | h26
          · rcases Nat.lt_or_ge b 50468760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1326 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1327 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50468780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1328 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1329 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468810 with h30 | h30
          · rcases Nat.lt_or_ge b 50468800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1330 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50468850 with h34 | h34
        · rcases Nat.lt_or_ge b 50468840 with h33 | h33
          · rcases Nat.lt_or_ge b 50468830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1333 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1334 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1335 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468870 with h36 | h36
          · rcases Nat.lt_or_ge b 50468860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1336 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1338 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50468940 with h43 | h43
      · rcases Nat.lt_or_ge b 50468910 with h40 | h40
        · rcases Nat.lt_or_ge b 50468900 with h39 | h39
          · rcases Nat.lt_or_ge b 50468890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1339 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1340 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1341 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468930 with h42 | h42
          · rcases Nat.lt_or_ge b 50468920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1342 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1344 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50468970 with h46 | h46
        · rcases Nat.lt_or_ge b 50468960 with h45 | h45
          · rcases Nat.lt_or_ge b 50468950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1345 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1346 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1347 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50468990 with h48 | h48
          · rcases Nat.lt_or_ge b 50468980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1348 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp10_k1350 b hb (by omega) (by omega)
