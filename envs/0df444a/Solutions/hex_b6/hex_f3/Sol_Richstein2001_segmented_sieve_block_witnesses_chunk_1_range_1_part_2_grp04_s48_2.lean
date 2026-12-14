-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_s48
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:58:52.703549+00:00
-- url     : https://prove2.me/submissions/590f3774-ca71-4a8b-9b19-2a9891cf546f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_82.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2351
import Theorems.hex_69.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2352
import Theorems.hex_5f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2353
import Theorems.hex_b2.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2354
import Theorems.hex_33.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2355
import Theorems.hex_d1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2356
import Theorems.hex_46.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2357
import Theorems.hex_42.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2358
import Theorems.hex_d7.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2359
import Theorems.hex_bc.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2360
import Theorems.hex_0d.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2361
import Theorems.hex_73.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2362
import Theorems.hex_f8.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2363
import Theorems.hex_e5.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2364
import Theorems.hex_cd.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2365
import Theorems.hex_e7.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2366
import Theorems.hex_3c.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2367
import Theorems.hex_64.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2368
import Theorems.hex_39.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2369
import Theorems.hex_eb.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2370
import Theorems.hex_4e.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2371
import Theorems.hex_2f.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2372
import Theorems.hex_70.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2373
import Theorems.hex_88.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2374
import Theorems.hex_ef.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2375
import Theorems.hex_10.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2376
import Theorems.hex_d0.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2377
import Theorems.hex_ee.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2378
import Theorems.hex_16.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2379
import Theorems.hex_c5.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2380
import Theorems.hex_e7.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2381
import Theorems.hex_fb.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2382
import Theorems.hex_f2.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2383
import Theorems.hex_c8.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2384
import Theorems.hex_36.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2385
import Theorems.hex_c3.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2386
import Theorems.hex_ed.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2387
import Theorems.hex_6b.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2388
import Theorems.hex_08.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2389
import Theorems.hex_56.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2390
import Theorems.hex_4a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2391
import Theorems.hex_2c.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2392
import Theorems.hex_6b.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2393
import Theorems.hex_bb.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2394
import Theorems.hex_91.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2395
import Theorems.hex_80.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2396
import Theorems.hex_0b.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2397
import Theorems.hex_40.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2398
import Theorems.hex_e7.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2399
import Theorems.hex_93.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51143500 <= b) (hhi : b < 51144000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51143750 : b < 51143750 then
    if h_51143620 : b < 51143620 then
      if h_51143560 : b < 51143560 then
        if h_51143530 : b < 51143530 then
          if h_51143510 : b < 51143510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2351 b hb (by omega) (by omega)
          else
            if h_51143520 : b < 51143520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2353 b hb (by omega) (by omega)
        else
          if h_51143540 : b < 51143540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2354 b hb (by omega) (by omega)
          else
            if h_51143550 : b < 51143550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2356 b hb (by omega) (by omega)
      else
        if h_51143590 : b < 51143590 then
          if h_51143570 : b < 51143570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2357 b hb (by omega) (by omega)
          else
            if h_51143580 : b < 51143580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2359 b hb (by omega) (by omega)
        else
          if h_51143600 : b < 51143600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2360 b hb (by omega) (by omega)
          else
            if h_51143610 : b < 51143610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2362 b hb (by omega) (by omega)
    else
      if h_51143680 : b < 51143680 then
        if h_51143650 : b < 51143650 then
          if h_51143630 : b < 51143630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2363 b hb (by omega) (by omega)
          else
            if h_51143640 : b < 51143640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2365 b hb (by omega) (by omega)
        else
          if h_51143660 : b < 51143660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2366 b hb (by omega) (by omega)
          else
            if h_51143670 : b < 51143670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2368 b hb (by omega) (by omega)
      else
        if h_51143710 : b < 51143710 then
          if h_51143690 : b < 51143690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2369 b hb (by omega) (by omega)
          else
            if h_51143700 : b < 51143700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2371 b hb (by omega) (by omega)
        else
          if h_51143730 : b < 51143730 then
            if h_51143720 : b < 51143720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2373 b hb (by omega) (by omega)
          else
            if h_51143740 : b < 51143740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2375 b hb (by omega) (by omega)
  else
    if h_51143870 : b < 51143870 then
      if h_51143810 : b < 51143810 then
        if h_51143780 : b < 51143780 then
          if h_51143760 : b < 51143760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2376 b hb (by omega) (by omega)
          else
            if h_51143770 : b < 51143770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2378 b hb (by omega) (by omega)
        else
          if h_51143790 : b < 51143790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2379 b hb (by omega) (by omega)
          else
            if h_51143800 : b < 51143800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2381 b hb (by omega) (by omega)
      else
        if h_51143840 : b < 51143840 then
          if h_51143820 : b < 51143820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2382 b hb (by omega) (by omega)
          else
            if h_51143830 : b < 51143830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2384 b hb (by omega) (by omega)
        else
          if h_51143850 : b < 51143850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2385 b hb (by omega) (by omega)
          else
            if h_51143860 : b < 51143860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2387 b hb (by omega) (by omega)
    else
      if h_51143930 : b < 51143930 then
        if h_51143900 : b < 51143900 then
          if h_51143880 : b < 51143880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2388 b hb (by omega) (by omega)
          else
            if h_51143890 : b < 51143890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2390 b hb (by omega) (by omega)
        else
          if h_51143910 : b < 51143910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2391 b hb (by omega) (by omega)
          else
            if h_51143920 : b < 51143920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2393 b hb (by omega) (by omega)
      else
        if h_51143960 : b < 51143960 then
          if h_51143940 : b < 51143940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2394 b hb (by omega) (by omega)
          else
            if h_51143950 : b < 51143950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2396 b hb (by omega) (by omega)
        else
          if h_51143980 : b < 51143980 then
            if h_51143970 : b < 51143970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2398 b hb (by omega) (by omega)
          else
            if h_51143990 : b < 51143990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp04_k2400 b hb (by omega) (by omega)
