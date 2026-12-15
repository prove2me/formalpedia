-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_s16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:06:16.372529+00:00
-- url     : https://prove2.me/submissions/f3e0b378-e028-47d4-b26d-d12c89a853c9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_33.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0751
import Theorems.hex_18.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0752
import Theorems.hex_d6.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0753
import Theorems.hex_aa.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0754
import Theorems.hex_fc.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0755
import Theorems.hex_e6.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0756
import Theorems.hex_64.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0757
import Theorems.hex_c5.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0758
import Theorems.hex_da.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0759
import Theorems.hex_55.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0760
import Theorems.hex_c1.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0761
import Theorems.hex_29.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0762
import Theorems.hex_d3.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0763
import Theorems.hex_67.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0764
import Theorems.hex_60.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0765
import Theorems.hex_b2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0766
import Theorems.hex_03.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0767
import Theorems.hex_ba.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0768
import Theorems.hex_35.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0769
import Theorems.hex_6f.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0770
import Theorems.hex_21.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0771
import Theorems.hex_d6.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0772
import Theorems.hex_9a.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0773
import Theorems.hex_bf.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0774
import Theorems.hex_d3.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0775
import Theorems.hex_c9.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0776
import Theorems.hex_c2.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0777
import Theorems.hex_49.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0778
import Theorems.hex_77.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0779
import Theorems.hex_27.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0780
import Theorems.hex_1e.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0781
import Theorems.hex_49.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0782
import Theorems.hex_a8.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0783
import Theorems.hex_47.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0784
import Theorems.hex_5d.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0785
import Theorems.hex_85.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0786
import Theorems.hex_5e.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0787
import Theorems.hex_2a.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0788
import Theorems.hex_95.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0789
import Theorems.hex_91.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0790
import Theorems.hex_ce.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0791
import Theorems.hex_77.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0792
import Theorems.hex_27.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0793
import Theorems.hex_03.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0794
import Theorems.hex_98.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0795
import Theorems.hex_0f.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0796
import Theorems.hex_5a.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0797
import Theorems.hex_20.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0798
import Theorems.hex_a5.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0799
import Theorems.hex_c5.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51847500 <= b) (hhi : b < 51848000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51847750 : b < 51847750 then
    if h_51847620 : b < 51847620 then
      if h_51847560 : b < 51847560 then
        if h_51847530 : b < 51847530 then
          if h_51847510 : b < 51847510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0751 b hb (by omega) (by omega)
          else
            if h_51847520 : b < 51847520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0753 b hb (by omega) (by omega)
        else
          if h_51847540 : b < 51847540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0754 b hb (by omega) (by omega)
          else
            if h_51847550 : b < 51847550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0756 b hb (by omega) (by omega)
      else
        if h_51847590 : b < 51847590 then
          if h_51847570 : b < 51847570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0757 b hb (by omega) (by omega)
          else
            if h_51847580 : b < 51847580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0759 b hb (by omega) (by omega)
        else
          if h_51847600 : b < 51847600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0760 b hb (by omega) (by omega)
          else
            if h_51847610 : b < 51847610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0762 b hb (by omega) (by omega)
    else
      if h_51847680 : b < 51847680 then
        if h_51847650 : b < 51847650 then
          if h_51847630 : b < 51847630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0763 b hb (by omega) (by omega)
          else
            if h_51847640 : b < 51847640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0765 b hb (by omega) (by omega)
        else
          if h_51847660 : b < 51847660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0766 b hb (by omega) (by omega)
          else
            if h_51847670 : b < 51847670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0768 b hb (by omega) (by omega)
      else
        if h_51847710 : b < 51847710 then
          if h_51847690 : b < 51847690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0769 b hb (by omega) (by omega)
          else
            if h_51847700 : b < 51847700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0771 b hb (by omega) (by omega)
        else
          if h_51847730 : b < 51847730 then
            if h_51847720 : b < 51847720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0773 b hb (by omega) (by omega)
          else
            if h_51847740 : b < 51847740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0775 b hb (by omega) (by omega)
  else
    if h_51847870 : b < 51847870 then
      if h_51847810 : b < 51847810 then
        if h_51847780 : b < 51847780 then
          if h_51847760 : b < 51847760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0776 b hb (by omega) (by omega)
          else
            if h_51847770 : b < 51847770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0778 b hb (by omega) (by omega)
        else
          if h_51847790 : b < 51847790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0779 b hb (by omega) (by omega)
          else
            if h_51847800 : b < 51847800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0781 b hb (by omega) (by omega)
      else
        if h_51847840 : b < 51847840 then
          if h_51847820 : b < 51847820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0782 b hb (by omega) (by omega)
          else
            if h_51847830 : b < 51847830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0784 b hb (by omega) (by omega)
        else
          if h_51847850 : b < 51847850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0785 b hb (by omega) (by omega)
          else
            if h_51847860 : b < 51847860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0787 b hb (by omega) (by omega)
    else
      if h_51847930 : b < 51847930 then
        if h_51847900 : b < 51847900 then
          if h_51847880 : b < 51847880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0788 b hb (by omega) (by omega)
          else
            if h_51847890 : b < 51847890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0790 b hb (by omega) (by omega)
        else
          if h_51847910 : b < 51847910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0791 b hb (by omega) (by omega)
          else
            if h_51847920 : b < 51847920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0793 b hb (by omega) (by omega)
      else
        if h_51847960 : b < 51847960 then
          if h_51847940 : b < 51847940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0794 b hb (by omega) (by omega)
          else
            if h_51847950 : b < 51847950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0796 b hb (by omega) (by omega)
        else
          if h_51847980 : b < 51847980 then
            if h_51847970 : b < 51847970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0798 b hb (by omega) (by omega)
          else
            if h_51847990 : b < 51847990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp22_k0800 b hb (by omega) (by omega)
