-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_s51
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:51:12.528995+00:00
-- url     : https://prove2.me/submissions/31c8fd8e-72a3-44a9-9877-9c7b711f4b90

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e1.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2501
import Theorems.hex_cd.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2502
import Theorems.hex_0c.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2503
import Theorems.hex_e7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2504
import Theorems.hex_86.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2505
import Theorems.hex_1e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2506
import Theorems.hex_8d.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2507
import Theorems.hex_34.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2508
import Theorems.hex_ad.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2509
import Theorems.hex_c5.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2510
import Theorems.hex_24.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2511
import Theorems.hex_14.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2512
import Theorems.hex_94.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2513
import Theorems.hex_8f.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2514
import Theorems.hex_8f.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2515
import Theorems.hex_26.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2516
import Theorems.hex_fc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2517
import Theorems.hex_2a.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2518
import Theorems.hex_99.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2519
import Theorems.hex_d2.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2520
import Theorems.hex_74.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2521
import Theorems.hex_2d.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2522
import Theorems.hex_c3.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2523
import Theorems.hex_53.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2524
import Theorems.hex_8d.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2525
import Theorems.hex_bb.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2526
import Theorems.hex_35.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2527
import Theorems.hex_a1.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2528
import Theorems.hex_da.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2529
import Theorems.hex_c4.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2530
import Theorems.hex_f0.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2531
import Theorems.hex_ac.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2532
import Theorems.hex_e9.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2533
import Theorems.hex_97.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2534
import Theorems.hex_28.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2535
import Theorems.hex_aa.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2536
import Theorems.hex_c9.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2537
import Theorems.hex_4b.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2538
import Theorems.hex_f2.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2539
import Theorems.hex_b9.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2540
import Theorems.hex_f1.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2541
import Theorems.hex_7b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2542
import Theorems.hex_f8.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2543
import Theorems.hex_5d.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2544
import Theorems.hex_d3.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2545
import Theorems.hex_cf.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2546
import Theorems.hex_c5.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2547
import Theorems.hex_5f.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2548
import Theorems.hex_80.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2549
import Theorems.hex_c2.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50876500 <= b) (hhi : b < 50877000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50876750 : b < 50876750 then
    if h_50876620 : b < 50876620 then
      if h_50876560 : b < 50876560 then
        if h_50876530 : b < 50876530 then
          if h_50876510 : b < 50876510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2501 b hb (by omega) (by omega)
          else
            if h_50876520 : b < 50876520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2503 b hb (by omega) (by omega)
        else
          if h_50876540 : b < 50876540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2504 b hb (by omega) (by omega)
          else
            if h_50876550 : b < 50876550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2506 b hb (by omega) (by omega)
      else
        if h_50876590 : b < 50876590 then
          if h_50876570 : b < 50876570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2507 b hb (by omega) (by omega)
          else
            if h_50876580 : b < 50876580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2509 b hb (by omega) (by omega)
        else
          if h_50876600 : b < 50876600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2510 b hb (by omega) (by omega)
          else
            if h_50876610 : b < 50876610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2512 b hb (by omega) (by omega)
    else
      if h_50876680 : b < 50876680 then
        if h_50876650 : b < 50876650 then
          if h_50876630 : b < 50876630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2513 b hb (by omega) (by omega)
          else
            if h_50876640 : b < 50876640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2515 b hb (by omega) (by omega)
        else
          if h_50876660 : b < 50876660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2516 b hb (by omega) (by omega)
          else
            if h_50876670 : b < 50876670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2518 b hb (by omega) (by omega)
      else
        if h_50876710 : b < 50876710 then
          if h_50876690 : b < 50876690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2519 b hb (by omega) (by omega)
          else
            if h_50876700 : b < 50876700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2521 b hb (by omega) (by omega)
        else
          if h_50876730 : b < 50876730 then
            if h_50876720 : b < 50876720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2523 b hb (by omega) (by omega)
          else
            if h_50876740 : b < 50876740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2525 b hb (by omega) (by omega)
  else
    if h_50876870 : b < 50876870 then
      if h_50876810 : b < 50876810 then
        if h_50876780 : b < 50876780 then
          if h_50876760 : b < 50876760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2526 b hb (by omega) (by omega)
          else
            if h_50876770 : b < 50876770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2528 b hb (by omega) (by omega)
        else
          if h_50876790 : b < 50876790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2529 b hb (by omega) (by omega)
          else
            if h_50876800 : b < 50876800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2531 b hb (by omega) (by omega)
      else
        if h_50876840 : b < 50876840 then
          if h_50876820 : b < 50876820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2532 b hb (by omega) (by omega)
          else
            if h_50876830 : b < 50876830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2534 b hb (by omega) (by omega)
        else
          if h_50876850 : b < 50876850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2535 b hb (by omega) (by omega)
          else
            if h_50876860 : b < 50876860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2537 b hb (by omega) (by omega)
    else
      if h_50876930 : b < 50876930 then
        if h_50876900 : b < 50876900 then
          if h_50876880 : b < 50876880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2538 b hb (by omega) (by omega)
          else
            if h_50876890 : b < 50876890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2540 b hb (by omega) (by omega)
        else
          if h_50876910 : b < 50876910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2541 b hb (by omega) (by omega)
          else
            if h_50876920 : b < 50876920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2543 b hb (by omega) (by omega)
      else
        if h_50876960 : b < 50876960 then
          if h_50876940 : b < 50876940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2544 b hb (by omega) (by omega)
          else
            if h_50876950 : b < 50876950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2546 b hb (by omega) (by omega)
        else
          if h_50876980 : b < 50876980 then
            if h_50876970 : b < 50876970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2548 b hb (by omega) (by omega)
          else
            if h_50876990 : b < 50876990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp18_k2550 b hb (by omega) (by omega)
