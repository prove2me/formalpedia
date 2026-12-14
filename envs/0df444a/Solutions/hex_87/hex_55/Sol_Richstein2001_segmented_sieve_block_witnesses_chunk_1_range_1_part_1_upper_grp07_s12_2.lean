-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:10:20.170966+00:00
-- url     : https://prove2.me/submissions/3d828cba-88ac-4e82-ba60-e05afe7b688f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_63.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0551
import Theorems.hex_06.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0552
import Theorems.hex_2d.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0553
import Theorems.hex_b5.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0554
import Theorems.hex_99.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0555
import Theorems.hex_b2.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0556
import Theorems.hex_76.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0557
import Theorems.hex_47.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0558
import Theorems.hex_85.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0559
import Theorems.hex_68.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0560
import Theorems.hex_26.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0561
import Theorems.hex_a1.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0562
import Theorems.hex_21.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0563
import Theorems.hex_4e.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0564
import Theorems.hex_63.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0565
import Theorems.hex_0e.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0566
import Theorems.hex_65.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0567
import Theorems.hex_b8.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0568
import Theorems.hex_94.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0569
import Theorems.hex_52.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0570
import Theorems.hex_c8.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0571
import Theorems.hex_18.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0572
import Theorems.hex_de.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0573
import Theorems.hex_cf.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0574
import Theorems.hex_87.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0575
import Theorems.hex_51.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0576
import Theorems.hex_af.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0577
import Theorems.hex_57.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0578
import Theorems.hex_ff.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0579
import Theorems.hex_ac.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0580
import Theorems.hex_20.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0581
import Theorems.hex_00.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0582
import Theorems.hex_cf.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0583
import Theorems.hex_15.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0584
import Theorems.hex_df.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0585
import Theorems.hex_24.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0586
import Theorems.hex_13.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0587
import Theorems.hex_21.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0588
import Theorems.hex_fa.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0589
import Theorems.hex_2c.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0590
import Theorems.hex_41.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0591
import Theorems.hex_60.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0592
import Theorems.hex_61.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0593
import Theorems.hex_5a.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0594
import Theorems.hex_71.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0595
import Theorems.hex_c6.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0596
import Theorems.hex_53.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0597
import Theorems.hex_c2.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0598
import Theorems.hex_60.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0599
import Theorems.hex_71.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0600

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50312500 <= b) (hhi : b < 50313000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50312750 : b < 50312750 then
    if h_50312620 : b < 50312620 then
      if h_50312560 : b < 50312560 then
        if h_50312530 : b < 50312530 then
          if h_50312510 : b < 50312510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0551 b hb (by omega) (by omega)
          else
            if h_50312520 : b < 50312520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0552 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0553 b hb (by omega) (by omega)
        else
          if h_50312540 : b < 50312540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0554 b hb (by omega) (by omega)
          else
            if h_50312550 : b < 50312550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0555 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0556 b hb (by omega) (by omega)
      else
        if h_50312590 : b < 50312590 then
          if h_50312570 : b < 50312570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0557 b hb (by omega) (by omega)
          else
            if h_50312580 : b < 50312580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0558 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0559 b hb (by omega) (by omega)
        else
          if h_50312600 : b < 50312600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0560 b hb (by omega) (by omega)
          else
            if h_50312610 : b < 50312610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0561 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0562 b hb (by omega) (by omega)
    else
      if h_50312680 : b < 50312680 then
        if h_50312650 : b < 50312650 then
          if h_50312630 : b < 50312630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0563 b hb (by omega) (by omega)
          else
            if h_50312640 : b < 50312640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0564 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0565 b hb (by omega) (by omega)
        else
          if h_50312660 : b < 50312660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0566 b hb (by omega) (by omega)
          else
            if h_50312670 : b < 50312670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0567 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0568 b hb (by omega) (by omega)
      else
        if h_50312710 : b < 50312710 then
          if h_50312690 : b < 50312690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0569 b hb (by omega) (by omega)
          else
            if h_50312700 : b < 50312700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0570 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0571 b hb (by omega) (by omega)
        else
          if h_50312730 : b < 50312730 then
            if h_50312720 : b < 50312720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0572 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0573 b hb (by omega) (by omega)
          else
            if h_50312740 : b < 50312740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0574 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0575 b hb (by omega) (by omega)
  else
    if h_50312870 : b < 50312870 then
      if h_50312810 : b < 50312810 then
        if h_50312780 : b < 50312780 then
          if h_50312760 : b < 50312760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0576 b hb (by omega) (by omega)
          else
            if h_50312770 : b < 50312770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0577 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0578 b hb (by omega) (by omega)
        else
          if h_50312790 : b < 50312790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0579 b hb (by omega) (by omega)
          else
            if h_50312800 : b < 50312800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0580 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0581 b hb (by omega) (by omega)
      else
        if h_50312840 : b < 50312840 then
          if h_50312820 : b < 50312820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0582 b hb (by omega) (by omega)
          else
            if h_50312830 : b < 50312830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0583 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0584 b hb (by omega) (by omega)
        else
          if h_50312850 : b < 50312850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0585 b hb (by omega) (by omega)
          else
            if h_50312860 : b < 50312860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0586 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0587 b hb (by omega) (by omega)
    else
      if h_50312930 : b < 50312930 then
        if h_50312900 : b < 50312900 then
          if h_50312880 : b < 50312880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0588 b hb (by omega) (by omega)
          else
            if h_50312890 : b < 50312890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0589 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0590 b hb (by omega) (by omega)
        else
          if h_50312910 : b < 50312910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0591 b hb (by omega) (by omega)
          else
            if h_50312920 : b < 50312920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0592 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0593 b hb (by omega) (by omega)
      else
        if h_50312960 : b < 50312960 then
          if h_50312940 : b < 50312940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0594 b hb (by omega) (by omega)
          else
            if h_50312950 : b < 50312950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0595 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0596 b hb (by omega) (by omega)
        else
          if h_50312980 : b < 50312980 then
            if h_50312970 : b < 50312970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0597 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0598 b hb (by omega) (by omega)
          else
            if h_50312990 : b < 50312990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0599 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k0600 b hb (by omega) (by omega)
