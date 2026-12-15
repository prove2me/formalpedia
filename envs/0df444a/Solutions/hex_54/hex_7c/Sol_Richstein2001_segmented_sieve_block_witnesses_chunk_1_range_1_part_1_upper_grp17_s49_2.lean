-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_s49
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:45:21.21449+00:00
-- url     : https://prove2.me/submissions/fe1541c9-1e12-4efb-80c4-1ec67ec5ae0c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_17.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2401
import Theorems.hex_d6.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2402
import Theorems.hex_5d.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2403
import Theorems.hex_24.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2404
import Theorems.hex_6b.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2405
import Theorems.hex_68.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2406
import Theorems.hex_5f.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2407
import Theorems.hex_0e.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2408
import Theorems.hex_8e.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2409
import Theorems.hex_5c.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2410
import Theorems.hex_41.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2411
import Theorems.hex_df.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2412
import Theorems.hex_6f.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2413
import Theorems.hex_e5.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2414
import Theorems.hex_32.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2415
import Theorems.hex_0a.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2416
import Theorems.hex_77.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2417
import Theorems.hex_87.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2418
import Theorems.hex_e5.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2419
import Theorems.hex_ec.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2420
import Theorems.hex_0a.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2421
import Theorems.hex_c6.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2422
import Theorems.hex_74.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2423
import Theorems.hex_69.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2424
import Theorems.hex_08.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2425
import Theorems.hex_27.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2426
import Theorems.hex_3c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2427
import Theorems.hex_c1.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2428
import Theorems.hex_64.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2429
import Theorems.hex_8c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2430
import Theorems.hex_b0.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2431
import Theorems.hex_6e.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2432
import Theorems.hex_3a.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2433
import Theorems.hex_e3.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2434
import Theorems.hex_54.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2435
import Theorems.hex_32.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2436
import Theorems.hex_32.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2437
import Theorems.hex_4d.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2438
import Theorems.hex_dc.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2439
import Theorems.hex_32.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2440
import Theorems.hex_66.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2441
import Theorems.hex_f7.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2442
import Theorems.hex_67.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2443
import Theorems.hex_a7.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2444
import Theorems.hex_39.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2445
import Theorems.hex_17.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2446
import Theorems.hex_61.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2447
import Theorems.hex_30.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2448
import Theorems.hex_8b.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2449
import Theorems.hex_1a.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2450

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50826000 <= b) (hhi : b < 50826500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50826250 : b < 50826250 then
    if h_50826120 : b < 50826120 then
      if h_50826060 : b < 50826060 then
        if h_50826030 : b < 50826030 then
          if h_50826010 : b < 50826010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2401 b hb (by omega) (by omega)
          else
            if h_50826020 : b < 50826020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2402 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2403 b hb (by omega) (by omega)
        else
          if h_50826040 : b < 50826040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2404 b hb (by omega) (by omega)
          else
            if h_50826050 : b < 50826050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2405 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2406 b hb (by omega) (by omega)
      else
        if h_50826090 : b < 50826090 then
          if h_50826070 : b < 50826070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2407 b hb (by omega) (by omega)
          else
            if h_50826080 : b < 50826080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2408 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2409 b hb (by omega) (by omega)
        else
          if h_50826100 : b < 50826100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2410 b hb (by omega) (by omega)
          else
            if h_50826110 : b < 50826110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2411 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2412 b hb (by omega) (by omega)
    else
      if h_50826180 : b < 50826180 then
        if h_50826150 : b < 50826150 then
          if h_50826130 : b < 50826130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2413 b hb (by omega) (by omega)
          else
            if h_50826140 : b < 50826140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2414 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2415 b hb (by omega) (by omega)
        else
          if h_50826160 : b < 50826160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2416 b hb (by omega) (by omega)
          else
            if h_50826170 : b < 50826170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2417 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2418 b hb (by omega) (by omega)
      else
        if h_50826210 : b < 50826210 then
          if h_50826190 : b < 50826190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2419 b hb (by omega) (by omega)
          else
            if h_50826200 : b < 50826200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2420 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2421 b hb (by omega) (by omega)
        else
          if h_50826230 : b < 50826230 then
            if h_50826220 : b < 50826220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2422 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2423 b hb (by omega) (by omega)
          else
            if h_50826240 : b < 50826240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2424 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2425 b hb (by omega) (by omega)
  else
    if h_50826370 : b < 50826370 then
      if h_50826310 : b < 50826310 then
        if h_50826280 : b < 50826280 then
          if h_50826260 : b < 50826260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2426 b hb (by omega) (by omega)
          else
            if h_50826270 : b < 50826270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2427 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2428 b hb (by omega) (by omega)
        else
          if h_50826290 : b < 50826290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2429 b hb (by omega) (by omega)
          else
            if h_50826300 : b < 50826300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2430 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2431 b hb (by omega) (by omega)
      else
        if h_50826340 : b < 50826340 then
          if h_50826320 : b < 50826320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2432 b hb (by omega) (by omega)
          else
            if h_50826330 : b < 50826330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2433 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2434 b hb (by omega) (by omega)
        else
          if h_50826350 : b < 50826350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2435 b hb (by omega) (by omega)
          else
            if h_50826360 : b < 50826360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2436 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2437 b hb (by omega) (by omega)
    else
      if h_50826430 : b < 50826430 then
        if h_50826400 : b < 50826400 then
          if h_50826380 : b < 50826380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2438 b hb (by omega) (by omega)
          else
            if h_50826390 : b < 50826390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2439 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2440 b hb (by omega) (by omega)
        else
          if h_50826410 : b < 50826410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2441 b hb (by omega) (by omega)
          else
            if h_50826420 : b < 50826420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2442 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2443 b hb (by omega) (by omega)
      else
        if h_50826460 : b < 50826460 then
          if h_50826440 : b < 50826440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2444 b hb (by omega) (by omega)
          else
            if h_50826450 : b < 50826450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2445 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2446 b hb (by omega) (by omega)
        else
          if h_50826480 : b < 50826480 then
            if h_50826470 : b < 50826470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2447 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2448 b hb (by omega) (by omega)
          else
            if h_50826490 : b < 50826490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2449 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k2450 b hb (by omega) (by omega)
