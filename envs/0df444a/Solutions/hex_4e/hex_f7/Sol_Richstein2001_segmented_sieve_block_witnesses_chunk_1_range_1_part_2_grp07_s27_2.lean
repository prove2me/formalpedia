-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_s27
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:08:37.72512+00:00
-- url     : https://prove2.me/submissions/d292ba6b-3a8c-462c-bd3b-8bc5d7503f88

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_19.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1301
import Theorems.hex_c9.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1302
import Theorems.hex_ce.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1303
import Theorems.hex_ec.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1304
import Theorems.hex_c2.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1305
import Theorems.hex_21.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1306
import Theorems.hex_5b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1307
import Theorems.hex_6a.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1308
import Theorems.hex_d0.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1309
import Theorems.hex_cd.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1310
import Theorems.hex_2f.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1311
import Theorems.hex_bd.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1312
import Theorems.hex_12.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1313
import Theorems.hex_87.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1314
import Theorems.hex_f6.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1315
import Theorems.hex_39.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1316
import Theorems.hex_18.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1317
import Theorems.hex_fc.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1318
import Theorems.hex_a4.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1319
import Theorems.hex_67.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1320
import Theorems.hex_62.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1321
import Theorems.hex_9d.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1322
import Theorems.hex_01.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1323
import Theorems.hex_7a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1324
import Theorems.hex_62.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1325
import Theorems.hex_e3.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1326
import Theorems.hex_cf.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1327
import Theorems.hex_aa.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1328
import Theorems.hex_bb.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1329
import Theorems.hex_b5.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1330
import Theorems.hex_62.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1331
import Theorems.hex_32.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1332
import Theorems.hex_e5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1333
import Theorems.hex_40.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1334
import Theorems.hex_88.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1335
import Theorems.hex_47.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1336
import Theorems.hex_f2.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1337
import Theorems.hex_46.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1338
import Theorems.hex_31.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1339
import Theorems.hex_31.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1340
import Theorems.hex_f8.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1341
import Theorems.hex_56.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1342
import Theorems.hex_30.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1343
import Theorems.hex_39.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1344
import Theorems.hex_f2.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1345
import Theorems.hex_79.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1346
import Theorems.hex_e8.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1347
import Theorems.hex_bc.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1348
import Theorems.hex_ff.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1349
import Theorems.hex_57.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51253000 <= b) (hhi : b < 51253500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51253250 : b < 51253250 then
    if h_51253120 : b < 51253120 then
      if h_51253060 : b < 51253060 then
        if h_51253030 : b < 51253030 then
          if h_51253010 : b < 51253010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1301 b hb (by omega) (by omega)
          else
            if h_51253020 : b < 51253020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1303 b hb (by omega) (by omega)
        else
          if h_51253040 : b < 51253040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1304 b hb (by omega) (by omega)
          else
            if h_51253050 : b < 51253050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1306 b hb (by omega) (by omega)
      else
        if h_51253090 : b < 51253090 then
          if h_51253070 : b < 51253070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1307 b hb (by omega) (by omega)
          else
            if h_51253080 : b < 51253080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1309 b hb (by omega) (by omega)
        else
          if h_51253100 : b < 51253100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1310 b hb (by omega) (by omega)
          else
            if h_51253110 : b < 51253110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1312 b hb (by omega) (by omega)
    else
      if h_51253180 : b < 51253180 then
        if h_51253150 : b < 51253150 then
          if h_51253130 : b < 51253130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1313 b hb (by omega) (by omega)
          else
            if h_51253140 : b < 51253140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1315 b hb (by omega) (by omega)
        else
          if h_51253160 : b < 51253160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1316 b hb (by omega) (by omega)
          else
            if h_51253170 : b < 51253170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1318 b hb (by omega) (by omega)
      else
        if h_51253210 : b < 51253210 then
          if h_51253190 : b < 51253190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1319 b hb (by omega) (by omega)
          else
            if h_51253200 : b < 51253200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1321 b hb (by omega) (by omega)
        else
          if h_51253230 : b < 51253230 then
            if h_51253220 : b < 51253220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1323 b hb (by omega) (by omega)
          else
            if h_51253240 : b < 51253240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1325 b hb (by omega) (by omega)
  else
    if h_51253370 : b < 51253370 then
      if h_51253310 : b < 51253310 then
        if h_51253280 : b < 51253280 then
          if h_51253260 : b < 51253260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1326 b hb (by omega) (by omega)
          else
            if h_51253270 : b < 51253270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1328 b hb (by omega) (by omega)
        else
          if h_51253290 : b < 51253290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1329 b hb (by omega) (by omega)
          else
            if h_51253300 : b < 51253300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1331 b hb (by omega) (by omega)
      else
        if h_51253340 : b < 51253340 then
          if h_51253320 : b < 51253320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1332 b hb (by omega) (by omega)
          else
            if h_51253330 : b < 51253330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1334 b hb (by omega) (by omega)
        else
          if h_51253350 : b < 51253350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1335 b hb (by omega) (by omega)
          else
            if h_51253360 : b < 51253360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1337 b hb (by omega) (by omega)
    else
      if h_51253430 : b < 51253430 then
        if h_51253400 : b < 51253400 then
          if h_51253380 : b < 51253380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1338 b hb (by omega) (by omega)
          else
            if h_51253390 : b < 51253390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1340 b hb (by omega) (by omega)
        else
          if h_51253410 : b < 51253410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1341 b hb (by omega) (by omega)
          else
            if h_51253420 : b < 51253420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1343 b hb (by omega) (by omega)
      else
        if h_51253460 : b < 51253460 then
          if h_51253440 : b < 51253440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1344 b hb (by omega) (by omega)
          else
            if h_51253450 : b < 51253450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1346 b hb (by omega) (by omega)
        else
          if h_51253480 : b < 51253480 then
            if h_51253470 : b < 51253470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1348 b hb (by omega) (by omega)
          else
            if h_51253490 : b < 51253490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp07_k1350 b hb (by omega) (by omega)
