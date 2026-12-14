-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s52
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:17:53.05794+00:00
-- url     : https://prove2.me/submissions/d4112a9c-dc84-47e0-9081-beed643b4274

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4c.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2551
import Theorems.hex_ae.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2552
import Theorems.hex_a7.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2553
import Theorems.hex_54.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2554
import Theorems.hex_22.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2555
import Theorems.hex_c5.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2556
import Theorems.hex_b8.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2557
import Theorems.hex_e4.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2558
import Theorems.hex_9e.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2559
import Theorems.hex_17.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2560
import Theorems.hex_11.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2561
import Theorems.hex_64.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2562
import Theorems.hex_33.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2563
import Theorems.hex_ab.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2564
import Theorems.hex_f5.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2565
import Theorems.hex_4a.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2566
import Theorems.hex_2c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2567
import Theorems.hex_97.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2568
import Theorems.hex_55.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2569
import Theorems.hex_29.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2570
import Theorems.hex_ea.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2571
import Theorems.hex_04.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2572
import Theorems.hex_a9.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2573
import Theorems.hex_50.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2574
import Theorems.hex_5f.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2575
import Theorems.hex_f3.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2576
import Theorems.hex_ae.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2577
import Theorems.hex_9b.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2578
import Theorems.hex_9a.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2579
import Theorems.hex_2d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2580
import Theorems.hex_7a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2581
import Theorems.hex_40.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2582
import Theorems.hex_df.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2583
import Theorems.hex_bc.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2584
import Theorems.hex_66.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2585
import Theorems.hex_41.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2586
import Theorems.hex_74.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2587
import Theorems.hex_46.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2588
import Theorems.hex_9c.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2589
import Theorems.hex_33.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2590
import Theorems.hex_43.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2591
import Theorems.hex_2c.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2592
import Theorems.hex_2a.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2593
import Theorems.hex_04.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2594
import Theorems.hex_70.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2595
import Theorems.hex_c1.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2596
import Theorems.hex_da.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2597
import Theorems.hex_2e.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2598
import Theorems.hex_ad.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2599
import Theorems.hex_1e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51385500 <= b) (hhi : b < 51386000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51385750 : b < 51385750 then
    if h_51385620 : b < 51385620 then
      if h_51385560 : b < 51385560 then
        if h_51385530 : b < 51385530 then
          if h_51385510 : b < 51385510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2551 b hb (by omega) (by omega)
          else
            if h_51385520 : b < 51385520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2553 b hb (by omega) (by omega)
        else
          if h_51385540 : b < 51385540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2554 b hb (by omega) (by omega)
          else
            if h_51385550 : b < 51385550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2556 b hb (by omega) (by omega)
      else
        if h_51385590 : b < 51385590 then
          if h_51385570 : b < 51385570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2557 b hb (by omega) (by omega)
          else
            if h_51385580 : b < 51385580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2559 b hb (by omega) (by omega)
        else
          if h_51385600 : b < 51385600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2560 b hb (by omega) (by omega)
          else
            if h_51385610 : b < 51385610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2562 b hb (by omega) (by omega)
    else
      if h_51385680 : b < 51385680 then
        if h_51385650 : b < 51385650 then
          if h_51385630 : b < 51385630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2563 b hb (by omega) (by omega)
          else
            if h_51385640 : b < 51385640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2565 b hb (by omega) (by omega)
        else
          if h_51385660 : b < 51385660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2566 b hb (by omega) (by omega)
          else
            if h_51385670 : b < 51385670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2568 b hb (by omega) (by omega)
      else
        if h_51385710 : b < 51385710 then
          if h_51385690 : b < 51385690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2569 b hb (by omega) (by omega)
          else
            if h_51385700 : b < 51385700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2571 b hb (by omega) (by omega)
        else
          if h_51385730 : b < 51385730 then
            if h_51385720 : b < 51385720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2573 b hb (by omega) (by omega)
          else
            if h_51385740 : b < 51385740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2575 b hb (by omega) (by omega)
  else
    if h_51385870 : b < 51385870 then
      if h_51385810 : b < 51385810 then
        if h_51385780 : b < 51385780 then
          if h_51385760 : b < 51385760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2576 b hb (by omega) (by omega)
          else
            if h_51385770 : b < 51385770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2578 b hb (by omega) (by omega)
        else
          if h_51385790 : b < 51385790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2579 b hb (by omega) (by omega)
          else
            if h_51385800 : b < 51385800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2581 b hb (by omega) (by omega)
      else
        if h_51385840 : b < 51385840 then
          if h_51385820 : b < 51385820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2582 b hb (by omega) (by omega)
          else
            if h_51385830 : b < 51385830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2584 b hb (by omega) (by omega)
        else
          if h_51385850 : b < 51385850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2585 b hb (by omega) (by omega)
          else
            if h_51385860 : b < 51385860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2587 b hb (by omega) (by omega)
    else
      if h_51385930 : b < 51385930 then
        if h_51385900 : b < 51385900 then
          if h_51385880 : b < 51385880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2588 b hb (by omega) (by omega)
          else
            if h_51385890 : b < 51385890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2590 b hb (by omega) (by omega)
        else
          if h_51385910 : b < 51385910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2591 b hb (by omega) (by omega)
          else
            if h_51385920 : b < 51385920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2593 b hb (by omega) (by omega)
      else
        if h_51385960 : b < 51385960 then
          if h_51385940 : b < 51385940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2594 b hb (by omega) (by omega)
          else
            if h_51385950 : b < 51385950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2596 b hb (by omega) (by omega)
        else
          if h_51385980 : b < 51385980 then
            if h_51385970 : b < 51385970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2598 b hb (by omega) (by omega)
          else
            if h_51385990 : b < 51385990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k2600 b hb (by omega) (by omega)
