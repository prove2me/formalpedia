-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:40:21.783883+00:00
-- url     : https://prove2.me/submissions/eeefc2b4-cdbd-40d4-b026-7bac8969d5b8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_00.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0751
import Theorems.hex_2e.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0752
import Theorems.hex_26.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0753
import Theorems.hex_e9.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0754
import Theorems.hex_1e.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0755
import Theorems.hex_8f.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0756
import Theorems.hex_25.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0757
import Theorems.hex_b6.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0758
import Theorems.hex_cb.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0759
import Theorems.hex_f1.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0760
import Theorems.hex_81.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0761
import Theorems.hex_1d.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0762
import Theorems.hex_8d.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0763
import Theorems.hex_c8.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0764
import Theorems.hex_b5.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0765
import Theorems.hex_1e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0766
import Theorems.hex_3d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0767
import Theorems.hex_82.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0768
import Theorems.hex_22.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0769
import Theorems.hex_c8.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0770
import Theorems.hex_dc.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0771
import Theorems.hex_9a.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0772
import Theorems.hex_3e.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0773
import Theorems.hex_f0.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0774
import Theorems.hex_df.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0775
import Theorems.hex_6a.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0776
import Theorems.hex_c1.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0777
import Theorems.hex_c2.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0778
import Theorems.hex_0e.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0779
import Theorems.hex_e4.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0780
import Theorems.hex_61.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0781
import Theorems.hex_36.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0782
import Theorems.hex_30.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0783
import Theorems.hex_2f.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0784
import Theorems.hex_e7.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0785
import Theorems.hex_05.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0786
import Theorems.hex_f4.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0787
import Theorems.hex_8a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0788
import Theorems.hex_8b.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0789
import Theorems.hex_cd.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0790
import Theorems.hex_51.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0791
import Theorems.hex_55.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0792
import Theorems.hex_4a.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0793
import Theorems.hex_7b.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0794
import Theorems.hex_81.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0795
import Theorems.hex_f9.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0796
import Theorems.hex_f3.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0797
import Theorems.hex_8b.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0798
import Theorems.hex_92.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0799
import Theorems.hex_26.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50007500 <= b) (hhi : b < 50008000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50007750 : b < 50007750 then
    if h_50007620 : b < 50007620 then
      if h_50007560 : b < 50007560 then
        if h_50007530 : b < 50007530 then
          if h_50007510 : b < 50007510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0751 b hb (by omega) (by omega)
          else
            if h_50007520 : b < 50007520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0753 b hb (by omega) (by omega)
        else
          if h_50007540 : b < 50007540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0754 b hb (by omega) (by omega)
          else
            if h_50007550 : b < 50007550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0756 b hb (by omega) (by omega)
      else
        if h_50007590 : b < 50007590 then
          if h_50007570 : b < 50007570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0757 b hb (by omega) (by omega)
          else
            if h_50007580 : b < 50007580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0759 b hb (by omega) (by omega)
        else
          if h_50007600 : b < 50007600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0760 b hb (by omega) (by omega)
          else
            if h_50007610 : b < 50007610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0762 b hb (by omega) (by omega)
    else
      if h_50007680 : b < 50007680 then
        if h_50007650 : b < 50007650 then
          if h_50007630 : b < 50007630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0763 b hb (by omega) (by omega)
          else
            if h_50007640 : b < 50007640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0765 b hb (by omega) (by omega)
        else
          if h_50007660 : b < 50007660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0766 b hb (by omega) (by omega)
          else
            if h_50007670 : b < 50007670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0768 b hb (by omega) (by omega)
      else
        if h_50007710 : b < 50007710 then
          if h_50007690 : b < 50007690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0769 b hb (by omega) (by omega)
          else
            if h_50007700 : b < 50007700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0771 b hb (by omega) (by omega)
        else
          if h_50007730 : b < 50007730 then
            if h_50007720 : b < 50007720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0773 b hb (by omega) (by omega)
          else
            if h_50007740 : b < 50007740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0775 b hb (by omega) (by omega)
  else
    if h_50007870 : b < 50007870 then
      if h_50007810 : b < 50007810 then
        if h_50007780 : b < 50007780 then
          if h_50007760 : b < 50007760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0776 b hb (by omega) (by omega)
          else
            if h_50007770 : b < 50007770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0778 b hb (by omega) (by omega)
        else
          if h_50007790 : b < 50007790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0779 b hb (by omega) (by omega)
          else
            if h_50007800 : b < 50007800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0781 b hb (by omega) (by omega)
      else
        if h_50007840 : b < 50007840 then
          if h_50007820 : b < 50007820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0782 b hb (by omega) (by omega)
          else
            if h_50007830 : b < 50007830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0784 b hb (by omega) (by omega)
        else
          if h_50007850 : b < 50007850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0785 b hb (by omega) (by omega)
          else
            if h_50007860 : b < 50007860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0787 b hb (by omega) (by omega)
    else
      if h_50007930 : b < 50007930 then
        if h_50007900 : b < 50007900 then
          if h_50007880 : b < 50007880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0788 b hb (by omega) (by omega)
          else
            if h_50007890 : b < 50007890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0790 b hb (by omega) (by omega)
        else
          if h_50007910 : b < 50007910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0791 b hb (by omega) (by omega)
          else
            if h_50007920 : b < 50007920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0793 b hb (by omega) (by omega)
      else
        if h_50007960 : b < 50007960 then
          if h_50007940 : b < 50007940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0794 b hb (by omega) (by omega)
          else
            if h_50007950 : b < 50007950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0796 b hb (by omega) (by omega)
        else
          if h_50007980 : b < 50007980 then
            if h_50007970 : b < 50007970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0798 b hb (by omega) (by omega)
          else
            if h_50007990 : b < 50007990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0800 b hb (by omega) (by omega)
