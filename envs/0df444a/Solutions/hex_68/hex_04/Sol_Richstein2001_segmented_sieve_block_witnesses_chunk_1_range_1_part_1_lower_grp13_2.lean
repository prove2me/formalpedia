-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:28:31.21004+00:00
-- url     : https://prove2.me/submissions/83827334-b8b1-43cb-96cf-94a30923b533

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_29.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0601
import Theorems.hex_b3.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0602
import Theorems.hex_75.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0603
import Theorems.hex_c5.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0604
import Theorems.hex_d1.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0605
import Theorems.hex_65.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0606
import Theorems.hex_ce.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0607
import Theorems.hex_e4.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0608
import Theorems.hex_9f.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0609
import Theorems.hex_c8.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0610
import Theorems.hex_1c.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0611
import Theorems.hex_ea.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0612
import Theorems.hex_72.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0613
import Theorems.hex_59.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0614
import Theorems.hex_b6.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0615
import Theorems.hex_2a.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0616
import Theorems.hex_6f.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0617
import Theorems.hex_92.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0618
import Theorems.hex_37.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0619
import Theorems.hex_65.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0620
import Theorems.hex_43.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0621
import Theorems.hex_a5.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0622
import Theorems.hex_31.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0623
import Theorems.hex_65.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0624
import Theorems.hex_46.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0625
import Theorems.hex_25.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0626
import Theorems.hex_c8.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0627
import Theorems.hex_09.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0628
import Theorems.hex_01.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0629
import Theorems.hex_cf.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0630
import Theorems.hex_a5.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0631
import Theorems.hex_0b.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0632
import Theorems.hex_25.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0633
import Theorems.hex_bf.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0634
import Theorems.hex_db.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0635
import Theorems.hex_8d.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0636
import Theorems.hex_0a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0637
import Theorems.hex_f8.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0638
import Theorems.hex_1b.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0639
import Theorems.hex_c6.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0640
import Theorems.hex_9b.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0641
import Theorems.hex_d1.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0642
import Theorems.hex_1a.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0643
import Theorems.hex_a1.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0644
import Theorems.hex_78.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0645
import Theorems.hex_b4.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0646
import Theorems.hex_9f.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0647
import Theorems.hex_2a.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0648
import Theorems.hex_12.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0649
import Theorems.hex_dd.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0650

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50006000 <= b) (hhi : b < 50006500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50006250 : b < 50006250 then
    if h_50006120 : b < 50006120 then
      if h_50006060 : b < 50006060 then
        if h_50006030 : b < 50006030 then
          if h_50006010 : b < 50006010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0601 b hb (by omega) (by omega)
          else
            if h_50006020 : b < 50006020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0602 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0603 b hb (by omega) (by omega)
        else
          if h_50006040 : b < 50006040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0604 b hb (by omega) (by omega)
          else
            if h_50006050 : b < 50006050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0605 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0606 b hb (by omega) (by omega)
      else
        if h_50006090 : b < 50006090 then
          if h_50006070 : b < 50006070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0607 b hb (by omega) (by omega)
          else
            if h_50006080 : b < 50006080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0608 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0609 b hb (by omega) (by omega)
        else
          if h_50006100 : b < 50006100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0610 b hb (by omega) (by omega)
          else
            if h_50006110 : b < 50006110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0611 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0612 b hb (by omega) (by omega)
    else
      if h_50006180 : b < 50006180 then
        if h_50006150 : b < 50006150 then
          if h_50006130 : b < 50006130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0613 b hb (by omega) (by omega)
          else
            if h_50006140 : b < 50006140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0614 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0615 b hb (by omega) (by omega)
        else
          if h_50006160 : b < 50006160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0616 b hb (by omega) (by omega)
          else
            if h_50006170 : b < 50006170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0617 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0618 b hb (by omega) (by omega)
      else
        if h_50006210 : b < 50006210 then
          if h_50006190 : b < 50006190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0619 b hb (by omega) (by omega)
          else
            if h_50006200 : b < 50006200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0620 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0621 b hb (by omega) (by omega)
        else
          if h_50006230 : b < 50006230 then
            if h_50006220 : b < 50006220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0622 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0623 b hb (by omega) (by omega)
          else
            if h_50006240 : b < 50006240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0624 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0625 b hb (by omega) (by omega)
  else
    if h_50006370 : b < 50006370 then
      if h_50006310 : b < 50006310 then
        if h_50006280 : b < 50006280 then
          if h_50006260 : b < 50006260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0626 b hb (by omega) (by omega)
          else
            if h_50006270 : b < 50006270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0627 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0628 b hb (by omega) (by omega)
        else
          if h_50006290 : b < 50006290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0629 b hb (by omega) (by omega)
          else
            if h_50006300 : b < 50006300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0630 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0631 b hb (by omega) (by omega)
      else
        if h_50006340 : b < 50006340 then
          if h_50006320 : b < 50006320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0632 b hb (by omega) (by omega)
          else
            if h_50006330 : b < 50006330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0633 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0634 b hb (by omega) (by omega)
        else
          if h_50006350 : b < 50006350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0635 b hb (by omega) (by omega)
          else
            if h_50006360 : b < 50006360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0636 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0637 b hb (by omega) (by omega)
    else
      if h_50006430 : b < 50006430 then
        if h_50006400 : b < 50006400 then
          if h_50006380 : b < 50006380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0638 b hb (by omega) (by omega)
          else
            if h_50006390 : b < 50006390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0639 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0640 b hb (by omega) (by omega)
        else
          if h_50006410 : b < 50006410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0641 b hb (by omega) (by omega)
          else
            if h_50006420 : b < 50006420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0642 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0643 b hb (by omega) (by omega)
      else
        if h_50006460 : b < 50006460 then
          if h_50006440 : b < 50006440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0644 b hb (by omega) (by omega)
          else
            if h_50006450 : b < 50006450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0645 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0646 b hb (by omega) (by omega)
        else
          if h_50006480 : b < 50006480 then
            if h_50006470 : b < 50006470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0647 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0648 b hb (by omega) (by omega)
          else
            if h_50006490 : b < 50006490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0649 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0650 b hb (by omega) (by omega)
