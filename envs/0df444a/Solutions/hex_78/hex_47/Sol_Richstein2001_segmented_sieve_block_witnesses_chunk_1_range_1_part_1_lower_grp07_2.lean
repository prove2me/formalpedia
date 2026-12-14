-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp07
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:10:20.398311+00:00
-- url     : https://prove2.me/submissions/c7924b71-53d1-4614-adbf-7cf227f6fc93

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_30.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0301
import Theorems.hex_3d.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0302
import Theorems.hex_7d.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0303
import Theorems.hex_94.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0304
import Theorems.hex_df.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0305
import Theorems.hex_4b.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0306
import Theorems.hex_3d.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0307
import Theorems.hex_40.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0308
import Theorems.hex_e5.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0309
import Theorems.hex_ac.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0310
import Theorems.hex_7e.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0311
import Theorems.hex_14.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0312
import Theorems.hex_ab.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0313
import Theorems.hex_ad.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0314
import Theorems.hex_52.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0315
import Theorems.hex_3c.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0316
import Theorems.hex_ed.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0317
import Theorems.hex_7d.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0318
import Theorems.hex_4e.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0319
import Theorems.hex_4f.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0320
import Theorems.hex_60.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0321
import Theorems.hex_6a.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0322
import Theorems.hex_85.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0323
import Theorems.hex_0d.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0324
import Theorems.hex_1f.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0325
import Theorems.hex_10.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0326
import Theorems.hex_b5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0327
import Theorems.hex_82.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0328
import Theorems.hex_64.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0329
import Theorems.hex_2a.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0330
import Theorems.hex_1b.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0331
import Theorems.hex_72.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0332
import Theorems.hex_fc.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0333
import Theorems.hex_67.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0334
import Theorems.hex_32.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0335
import Theorems.hex_4b.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0336
import Theorems.hex_55.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0337
import Theorems.hex_a8.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0338
import Theorems.hex_e5.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0339
import Theorems.hex_59.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0340
import Theorems.hex_6c.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0341
import Theorems.hex_be.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0342
import Theorems.hex_30.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0343
import Theorems.hex_08.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0344
import Theorems.hex_9d.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0345
import Theorems.hex_c5.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0346
import Theorems.hex_21.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0347
import Theorems.hex_0f.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0348
import Theorems.hex_65.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0349
import Theorems.hex_16.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50003000 <= b) (hhi : b < 50003500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50003250 : b < 50003250 then
    if h_50003120 : b < 50003120 then
      if h_50003060 : b < 50003060 then
        if h_50003030 : b < 50003030 then
          if h_50003010 : b < 50003010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0301 b hb (by omega) (by omega)
          else
            if h_50003020 : b < 50003020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0303 b hb (by omega) (by omega)
        else
          if h_50003040 : b < 50003040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0304 b hb (by omega) (by omega)
          else
            if h_50003050 : b < 50003050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0306 b hb (by omega) (by omega)
      else
        if h_50003090 : b < 50003090 then
          if h_50003070 : b < 50003070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0307 b hb (by omega) (by omega)
          else
            if h_50003080 : b < 50003080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0309 b hb (by omega) (by omega)
        else
          if h_50003100 : b < 50003100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0310 b hb (by omega) (by omega)
          else
            if h_50003110 : b < 50003110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0312 b hb (by omega) (by omega)
    else
      if h_50003180 : b < 50003180 then
        if h_50003150 : b < 50003150 then
          if h_50003130 : b < 50003130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0313 b hb (by omega) (by omega)
          else
            if h_50003140 : b < 50003140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0315 b hb (by omega) (by omega)
        else
          if h_50003160 : b < 50003160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0316 b hb (by omega) (by omega)
          else
            if h_50003170 : b < 50003170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0318 b hb (by omega) (by omega)
      else
        if h_50003210 : b < 50003210 then
          if h_50003190 : b < 50003190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0319 b hb (by omega) (by omega)
          else
            if h_50003200 : b < 50003200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0321 b hb (by omega) (by omega)
        else
          if h_50003230 : b < 50003230 then
            if h_50003220 : b < 50003220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0323 b hb (by omega) (by omega)
          else
            if h_50003240 : b < 50003240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0325 b hb (by omega) (by omega)
  else
    if h_50003370 : b < 50003370 then
      if h_50003310 : b < 50003310 then
        if h_50003280 : b < 50003280 then
          if h_50003260 : b < 50003260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0326 b hb (by omega) (by omega)
          else
            if h_50003270 : b < 50003270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0328 b hb (by omega) (by omega)
        else
          if h_50003290 : b < 50003290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0329 b hb (by omega) (by omega)
          else
            if h_50003300 : b < 50003300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0331 b hb (by omega) (by omega)
      else
        if h_50003340 : b < 50003340 then
          if h_50003320 : b < 50003320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0332 b hb (by omega) (by omega)
          else
            if h_50003330 : b < 50003330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0334 b hb (by omega) (by omega)
        else
          if h_50003350 : b < 50003350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0335 b hb (by omega) (by omega)
          else
            if h_50003360 : b < 50003360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0337 b hb (by omega) (by omega)
    else
      if h_50003430 : b < 50003430 then
        if h_50003400 : b < 50003400 then
          if h_50003380 : b < 50003380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0338 b hb (by omega) (by omega)
          else
            if h_50003390 : b < 50003390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0340 b hb (by omega) (by omega)
        else
          if h_50003410 : b < 50003410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0341 b hb (by omega) (by omega)
          else
            if h_50003420 : b < 50003420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0343 b hb (by omega) (by omega)
      else
        if h_50003460 : b < 50003460 then
          if h_50003440 : b < 50003440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0344 b hb (by omega) (by omega)
          else
            if h_50003450 : b < 50003450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0346 b hb (by omega) (by omega)
        else
          if h_50003480 : b < 50003480 then
            if h_50003470 : b < 50003470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0348 b hb (by omega) (by omega)
          else
            if h_50003490 : b < 50003490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0350 b hb (by omega) (by omega)
