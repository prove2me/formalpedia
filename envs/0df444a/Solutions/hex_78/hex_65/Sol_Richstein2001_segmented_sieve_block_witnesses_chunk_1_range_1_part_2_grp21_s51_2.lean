-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:05:05.439681+00:00
-- url     : https://prove2.me/submissions/6d863946-0d4c-4ada-9a14-62dcd07b0d9f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_05.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2501
import Theorems.hex_4e.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2502
import Theorems.hex_f8.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2503
import Theorems.hex_2a.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2504
import Theorems.hex_07.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2505
import Theorems.hex_4c.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2506
import Theorems.hex_42.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2507
import Theorems.hex_02.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2508
import Theorems.hex_4c.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2509
import Theorems.hex_35.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2510
import Theorems.hex_dd.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2511
import Theorems.hex_01.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2512
import Theorems.hex_ff.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2513
import Theorems.hex_8d.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2514
import Theorems.hex_41.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2515
import Theorems.hex_12.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2516
import Theorems.hex_af.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2517
import Theorems.hex_d8.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2518
import Theorems.hex_1a.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2519
import Theorems.hex_60.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2520
import Theorems.hex_33.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2521
import Theorems.hex_f5.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2522
import Theorems.hex_62.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2523
import Theorems.hex_23.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2524
import Theorems.hex_b6.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2525
import Theorems.hex_c5.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2526
import Theorems.hex_53.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2527
import Theorems.hex_9a.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2528
import Theorems.hex_52.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2529
import Theorems.hex_bc.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2530
import Theorems.hex_86.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2531
import Theorems.hex_73.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2532
import Theorems.hex_d7.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2533
import Theorems.hex_c5.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2534
import Theorems.hex_46.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2535
import Theorems.hex_f2.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2536
import Theorems.hex_b2.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2537
import Theorems.hex_b0.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2538
import Theorems.hex_5b.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2539
import Theorems.hex_a0.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2540
import Theorems.hex_7d.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2541
import Theorems.hex_e8.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2542
import Theorems.hex_e4.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2543
import Theorems.hex_5a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2544
import Theorems.hex_b1.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2545
import Theorems.hex_cf.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2546
import Theorems.hex_65.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2547
import Theorems.hex_77.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2548
import Theorems.hex_16.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2549
import Theorems.hex_f2.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51825000 <= b) (hhi : b < 51825500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51825250 : b < 51825250 then
    if h_51825120 : b < 51825120 then
      if h_51825060 : b < 51825060 then
        if h_51825030 : b < 51825030 then
          if h_51825010 : b < 51825010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2501 b hb (by omega) (by omega)
          else
            if h_51825020 : b < 51825020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2503 b hb (by omega) (by omega)
        else
          if h_51825040 : b < 51825040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2504 b hb (by omega) (by omega)
          else
            if h_51825050 : b < 51825050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2506 b hb (by omega) (by omega)
      else
        if h_51825090 : b < 51825090 then
          if h_51825070 : b < 51825070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2507 b hb (by omega) (by omega)
          else
            if h_51825080 : b < 51825080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2509 b hb (by omega) (by omega)
        else
          if h_51825100 : b < 51825100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2510 b hb (by omega) (by omega)
          else
            if h_51825110 : b < 51825110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2512 b hb (by omega) (by omega)
    else
      if h_51825180 : b < 51825180 then
        if h_51825150 : b < 51825150 then
          if h_51825130 : b < 51825130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2513 b hb (by omega) (by omega)
          else
            if h_51825140 : b < 51825140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2515 b hb (by omega) (by omega)
        else
          if h_51825160 : b < 51825160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2516 b hb (by omega) (by omega)
          else
            if h_51825170 : b < 51825170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2518 b hb (by omega) (by omega)
      else
        if h_51825210 : b < 51825210 then
          if h_51825190 : b < 51825190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2519 b hb (by omega) (by omega)
          else
            if h_51825200 : b < 51825200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2521 b hb (by omega) (by omega)
        else
          if h_51825230 : b < 51825230 then
            if h_51825220 : b < 51825220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2523 b hb (by omega) (by omega)
          else
            if h_51825240 : b < 51825240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2525 b hb (by omega) (by omega)
  else
    if h_51825370 : b < 51825370 then
      if h_51825310 : b < 51825310 then
        if h_51825280 : b < 51825280 then
          if h_51825260 : b < 51825260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2526 b hb (by omega) (by omega)
          else
            if h_51825270 : b < 51825270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2528 b hb (by omega) (by omega)
        else
          if h_51825290 : b < 51825290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2529 b hb (by omega) (by omega)
          else
            if h_51825300 : b < 51825300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2531 b hb (by omega) (by omega)
      else
        if h_51825340 : b < 51825340 then
          if h_51825320 : b < 51825320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2532 b hb (by omega) (by omega)
          else
            if h_51825330 : b < 51825330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2534 b hb (by omega) (by omega)
        else
          if h_51825350 : b < 51825350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2535 b hb (by omega) (by omega)
          else
            if h_51825360 : b < 51825360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2537 b hb (by omega) (by omega)
    else
      if h_51825430 : b < 51825430 then
        if h_51825400 : b < 51825400 then
          if h_51825380 : b < 51825380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2538 b hb (by omega) (by omega)
          else
            if h_51825390 : b < 51825390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2540 b hb (by omega) (by omega)
        else
          if h_51825410 : b < 51825410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2541 b hb (by omega) (by omega)
          else
            if h_51825420 : b < 51825420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2543 b hb (by omega) (by omega)
      else
        if h_51825460 : b < 51825460 then
          if h_51825440 : b < 51825440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2544 b hb (by omega) (by omega)
          else
            if h_51825450 : b < 51825450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2546 b hb (by omega) (by omega)
        else
          if h_51825480 : b < 51825480 then
            if h_51825470 : b < 51825470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2548 b hb (by omega) (by omega)
          else
            if h_51825490 : b < 51825490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2550 b hb (by omega) (by omega)
