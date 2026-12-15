-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_s14
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:46:27.675206+00:00
-- url     : https://prove2.me/submissions/4bc63ad6-d746-4170-83f8-39544385eb71

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_6a.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0651
import Theorems.hex_a9.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0652
import Theorems.hex_f7.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0653
import Theorems.hex_da.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0654
import Theorems.hex_f8.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0655
import Theorems.hex_c1.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0656
import Theorems.hex_06.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0657
import Theorems.hex_eb.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0658
import Theorems.hex_03.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0659
import Theorems.hex_ae.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0660
import Theorems.hex_5b.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0661
import Theorems.hex_c6.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0662
import Theorems.hex_e0.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0663
import Theorems.hex_34.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0664
import Theorems.hex_83.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0665
import Theorems.hex_c9.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0666
import Theorems.hex_03.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0667
import Theorems.hex_39.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0668
import Theorems.hex_e0.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0669
import Theorems.hex_6f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0670
import Theorems.hex_e5.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0671
import Theorems.hex_c2.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0672
import Theorems.hex_f3.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0673
import Theorems.hex_df.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0674
import Theorems.hex_b9.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0675
import Theorems.hex_c7.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0676
import Theorems.hex_c1.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0677
import Theorems.hex_57.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0678
import Theorems.hex_2f.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0679
import Theorems.hex_a4.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0680
import Theorems.hex_9a.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0681
import Theorems.hex_b1.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0682
import Theorems.hex_b3.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0683
import Theorems.hex_48.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0684
import Theorems.hex_a3.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0685
import Theorems.hex_4f.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0686
import Theorems.hex_68.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0687
import Theorems.hex_5c.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0688
import Theorems.hex_a4.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0689
import Theorems.hex_9d.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0690
import Theorems.hex_c9.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0691
import Theorems.hex_07.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0692
import Theorems.hex_93.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0693
import Theorems.hex_7f.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0694
import Theorems.hex_79.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0695
import Theorems.hex_99.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0696
import Theorems.hex_15.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0697
import Theorems.hex_cf.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0698
import Theorems.hex_d8.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0699
import Theorems.hex_56.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0700

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50808500 <= b) (hhi : b < 50809000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50808750 : b < 50808750 then
    if h_50808620 : b < 50808620 then
      if h_50808560 : b < 50808560 then
        if h_50808530 : b < 50808530 then
          if h_50808510 : b < 50808510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0651 b hb (by omega) (by omega)
          else
            if h_50808520 : b < 50808520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0652 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0653 b hb (by omega) (by omega)
        else
          if h_50808540 : b < 50808540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0654 b hb (by omega) (by omega)
          else
            if h_50808550 : b < 50808550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0655 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0656 b hb (by omega) (by omega)
      else
        if h_50808590 : b < 50808590 then
          if h_50808570 : b < 50808570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0657 b hb (by omega) (by omega)
          else
            if h_50808580 : b < 50808580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0658 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0659 b hb (by omega) (by omega)
        else
          if h_50808600 : b < 50808600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0660 b hb (by omega) (by omega)
          else
            if h_50808610 : b < 50808610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0661 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0662 b hb (by omega) (by omega)
    else
      if h_50808680 : b < 50808680 then
        if h_50808650 : b < 50808650 then
          if h_50808630 : b < 50808630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0663 b hb (by omega) (by omega)
          else
            if h_50808640 : b < 50808640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0664 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0665 b hb (by omega) (by omega)
        else
          if h_50808660 : b < 50808660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0666 b hb (by omega) (by omega)
          else
            if h_50808670 : b < 50808670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0667 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0668 b hb (by omega) (by omega)
      else
        if h_50808710 : b < 50808710 then
          if h_50808690 : b < 50808690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0669 b hb (by omega) (by omega)
          else
            if h_50808700 : b < 50808700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0670 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0671 b hb (by omega) (by omega)
        else
          if h_50808730 : b < 50808730 then
            if h_50808720 : b < 50808720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0672 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0673 b hb (by omega) (by omega)
          else
            if h_50808740 : b < 50808740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0674 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0675 b hb (by omega) (by omega)
  else
    if h_50808870 : b < 50808870 then
      if h_50808810 : b < 50808810 then
        if h_50808780 : b < 50808780 then
          if h_50808760 : b < 50808760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0676 b hb (by omega) (by omega)
          else
            if h_50808770 : b < 50808770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0677 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0678 b hb (by omega) (by omega)
        else
          if h_50808790 : b < 50808790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0679 b hb (by omega) (by omega)
          else
            if h_50808800 : b < 50808800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0680 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0681 b hb (by omega) (by omega)
      else
        if h_50808840 : b < 50808840 then
          if h_50808820 : b < 50808820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0682 b hb (by omega) (by omega)
          else
            if h_50808830 : b < 50808830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0683 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0684 b hb (by omega) (by omega)
        else
          if h_50808850 : b < 50808850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0685 b hb (by omega) (by omega)
          else
            if h_50808860 : b < 50808860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0686 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0687 b hb (by omega) (by omega)
    else
      if h_50808930 : b < 50808930 then
        if h_50808900 : b < 50808900 then
          if h_50808880 : b < 50808880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0688 b hb (by omega) (by omega)
          else
            if h_50808890 : b < 50808890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0689 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0690 b hb (by omega) (by omega)
        else
          if h_50808910 : b < 50808910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0691 b hb (by omega) (by omega)
          else
            if h_50808920 : b < 50808920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0692 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0693 b hb (by omega) (by omega)
      else
        if h_50808960 : b < 50808960 then
          if h_50808940 : b < 50808940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0694 b hb (by omega) (by omega)
          else
            if h_50808950 : b < 50808950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0695 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0696 b hb (by omega) (by omega)
        else
          if h_50808980 : b < 50808980 then
            if h_50808970 : b < 50808970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0697 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0698 b hb (by omega) (by omega)
          else
            if h_50808990 : b < 50808990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0699 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k0700 b hb (by omega) (by omega)
