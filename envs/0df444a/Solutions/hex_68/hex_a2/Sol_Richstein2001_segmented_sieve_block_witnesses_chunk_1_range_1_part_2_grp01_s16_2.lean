-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s16
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:51:20.008168+00:00
-- url     : https://prove2.me/submissions/ecb0e081-e9ab-4e94-b80d-c706d1c5d0c8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_29.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0751
import Theorems.hex_de.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0752
import Theorems.hex_46.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0753
import Theorems.hex_31.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0754
import Theorems.hex_41.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0755
import Theorems.hex_5d.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0756
import Theorems.hex_5d.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0757
import Theorems.hex_08.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0758
import Theorems.hex_1d.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0759
import Theorems.hex_ad.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0760
import Theorems.hex_a8.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0761
import Theorems.hex_87.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0762
import Theorems.hex_da.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0763
import Theorems.hex_42.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0764
import Theorems.hex_4d.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0765
import Theorems.hex_d2.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0766
import Theorems.hex_3c.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0767
import Theorems.hex_87.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0768
import Theorems.hex_01.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0769
import Theorems.hex_5f.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0770
import Theorems.hex_2c.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0771
import Theorems.hex_9d.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0772
import Theorems.hex_30.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0773
import Theorems.hex_d3.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0774
import Theorems.hex_3b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0775
import Theorems.hex_49.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0776
import Theorems.hex_12.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0777
import Theorems.hex_bc.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0778
import Theorems.hex_a3.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0779
import Theorems.hex_b7.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0780
import Theorems.hex_6a.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0781
import Theorems.hex_66.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0782
import Theorems.hex_2e.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0783
import Theorems.hex_1c.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0784
import Theorems.hex_77.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0785
import Theorems.hex_dd.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0786
import Theorems.hex_5b.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0787
import Theorems.hex_20.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0788
import Theorems.hex_4c.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0789
import Theorems.hex_0f.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0790
import Theorems.hex_f2.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0791
import Theorems.hex_70.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0792
import Theorems.hex_32.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0793
import Theorems.hex_61.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0794
import Theorems.hex_93.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0795
import Theorems.hex_d5.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0796
import Theorems.hex_66.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0797
import Theorems.hex_a3.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0798
import Theorems.hex_47.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0799
import Theorems.hex_be.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0800

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51007500 <= b) (hhi : b < 51008000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51007750 : b < 51007750 then
    if h_51007620 : b < 51007620 then
      if h_51007560 : b < 51007560 then
        if h_51007530 : b < 51007530 then
          if h_51007510 : b < 51007510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0751 b hb (by omega) (by omega)
          else
            if h_51007520 : b < 51007520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0752 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0753 b hb (by omega) (by omega)
        else
          if h_51007540 : b < 51007540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0754 b hb (by omega) (by omega)
          else
            if h_51007550 : b < 51007550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0755 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0756 b hb (by omega) (by omega)
      else
        if h_51007590 : b < 51007590 then
          if h_51007570 : b < 51007570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0757 b hb (by omega) (by omega)
          else
            if h_51007580 : b < 51007580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0758 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0759 b hb (by omega) (by omega)
        else
          if h_51007600 : b < 51007600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0760 b hb (by omega) (by omega)
          else
            if h_51007610 : b < 51007610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0761 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0762 b hb (by omega) (by omega)
    else
      if h_51007680 : b < 51007680 then
        if h_51007650 : b < 51007650 then
          if h_51007630 : b < 51007630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0763 b hb (by omega) (by omega)
          else
            if h_51007640 : b < 51007640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0764 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0765 b hb (by omega) (by omega)
        else
          if h_51007660 : b < 51007660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0766 b hb (by omega) (by omega)
          else
            if h_51007670 : b < 51007670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0767 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0768 b hb (by omega) (by omega)
      else
        if h_51007710 : b < 51007710 then
          if h_51007690 : b < 51007690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0769 b hb (by omega) (by omega)
          else
            if h_51007700 : b < 51007700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0770 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0771 b hb (by omega) (by omega)
        else
          if h_51007730 : b < 51007730 then
            if h_51007720 : b < 51007720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0772 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0773 b hb (by omega) (by omega)
          else
            if h_51007740 : b < 51007740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0774 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0775 b hb (by omega) (by omega)
  else
    if h_51007870 : b < 51007870 then
      if h_51007810 : b < 51007810 then
        if h_51007780 : b < 51007780 then
          if h_51007760 : b < 51007760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0776 b hb (by omega) (by omega)
          else
            if h_51007770 : b < 51007770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0777 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0778 b hb (by omega) (by omega)
        else
          if h_51007790 : b < 51007790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0779 b hb (by omega) (by omega)
          else
            if h_51007800 : b < 51007800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0780 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0781 b hb (by omega) (by omega)
      else
        if h_51007840 : b < 51007840 then
          if h_51007820 : b < 51007820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0782 b hb (by omega) (by omega)
          else
            if h_51007830 : b < 51007830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0783 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0784 b hb (by omega) (by omega)
        else
          if h_51007850 : b < 51007850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0785 b hb (by omega) (by omega)
          else
            if h_51007860 : b < 51007860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0786 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0787 b hb (by omega) (by omega)
    else
      if h_51007930 : b < 51007930 then
        if h_51007900 : b < 51007900 then
          if h_51007880 : b < 51007880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0788 b hb (by omega) (by omega)
          else
            if h_51007890 : b < 51007890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0789 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0790 b hb (by omega) (by omega)
        else
          if h_51007910 : b < 51007910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0791 b hb (by omega) (by omega)
          else
            if h_51007920 : b < 51007920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0792 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0793 b hb (by omega) (by omega)
      else
        if h_51007960 : b < 51007960 then
          if h_51007940 : b < 51007940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0794 b hb (by omega) (by omega)
          else
            if h_51007950 : b < 51007950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0795 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0796 b hb (by omega) (by omega)
        else
          if h_51007980 : b < 51007980 then
            if h_51007970 : b < 51007970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0797 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0798 b hb (by omega) (by omega)
          else
            if h_51007990 : b < 51007990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0799 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0800 b hb (by omega) (by omega)
