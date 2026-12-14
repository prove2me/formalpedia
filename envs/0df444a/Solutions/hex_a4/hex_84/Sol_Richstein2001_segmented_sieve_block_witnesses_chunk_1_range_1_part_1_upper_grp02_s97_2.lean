-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_s97
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:53:45.870089+00:00
-- url     : https://prove2.me/submissions/e9783b62-3b8f-4e70-a839-798e34f15724

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2b.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4801
import Theorems.hex_f0.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4802
import Theorems.hex_03.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4803
import Theorems.hex_24.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4804
import Theorems.hex_c1.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4805
import Theorems.hex_d1.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4806
import Theorems.hex_eb.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4807
import Theorems.hex_19.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4808
import Theorems.hex_b4.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4809
import Theorems.hex_e5.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4810
import Theorems.hex_04.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4811
import Theorems.hex_71.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4812
import Theorems.hex_0d.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4813
import Theorems.hex_ed.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4814
import Theorems.hex_2c.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4815
import Theorems.hex_c9.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4816
import Theorems.hex_4f.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4817
import Theorems.hex_87.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4818
import Theorems.hex_53.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4819
import Theorems.hex_6f.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4820
import Theorems.hex_e7.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4821
import Theorems.hex_90.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4822
import Theorems.hex_a6.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4823
import Theorems.hex_73.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4824
import Theorems.hex_bb.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4825
import Theorems.hex_f1.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4826
import Theorems.hex_c7.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4827
import Theorems.hex_24.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4828
import Theorems.hex_29.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4829
import Theorems.hex_3d.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4830
import Theorems.hex_97.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4831
import Theorems.hex_c3.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4832
import Theorems.hex_d1.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4833
import Theorems.hex_a6.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4834
import Theorems.hex_f7.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4835
import Theorems.hex_41.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4836
import Theorems.hex_bd.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4837
import Theorems.hex_32.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4838
import Theorems.hex_a6.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4839
import Theorems.hex_7e.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4840
import Theorems.hex_a9.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4841
import Theorems.hex_56.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4842
import Theorems.hex_a0.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4843
import Theorems.hex_66.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4844
import Theorems.hex_ca.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4845
import Theorems.hex_fb.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4846
import Theorems.hex_81.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4847
import Theorems.hex_b6.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4848
import Theorems.hex_ac.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4849
import Theorems.hex_30.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50107500 <= b) (hhi : b < 50108000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50107750 : b < 50107750 then
    if h_50107620 : b < 50107620 then
      if h_50107560 : b < 50107560 then
        if h_50107530 : b < 50107530 then
          if h_50107510 : b < 50107510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4801 b hb (by omega) (by omega)
          else
            if h_50107520 : b < 50107520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4803 b hb (by omega) (by omega)
        else
          if h_50107540 : b < 50107540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4804 b hb (by omega) (by omega)
          else
            if h_50107550 : b < 50107550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4806 b hb (by omega) (by omega)
      else
        if h_50107590 : b < 50107590 then
          if h_50107570 : b < 50107570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4807 b hb (by omega) (by omega)
          else
            if h_50107580 : b < 50107580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4809 b hb (by omega) (by omega)
        else
          if h_50107600 : b < 50107600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4810 b hb (by omega) (by omega)
          else
            if h_50107610 : b < 50107610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4812 b hb (by omega) (by omega)
    else
      if h_50107680 : b < 50107680 then
        if h_50107650 : b < 50107650 then
          if h_50107630 : b < 50107630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4813 b hb (by omega) (by omega)
          else
            if h_50107640 : b < 50107640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4815 b hb (by omega) (by omega)
        else
          if h_50107660 : b < 50107660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4816 b hb (by omega) (by omega)
          else
            if h_50107670 : b < 50107670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4818 b hb (by omega) (by omega)
      else
        if h_50107710 : b < 50107710 then
          if h_50107690 : b < 50107690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4819 b hb (by omega) (by omega)
          else
            if h_50107700 : b < 50107700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4821 b hb (by omega) (by omega)
        else
          if h_50107730 : b < 50107730 then
            if h_50107720 : b < 50107720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4823 b hb (by omega) (by omega)
          else
            if h_50107740 : b < 50107740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4825 b hb (by omega) (by omega)
  else
    if h_50107870 : b < 50107870 then
      if h_50107810 : b < 50107810 then
        if h_50107780 : b < 50107780 then
          if h_50107760 : b < 50107760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4826 b hb (by omega) (by omega)
          else
            if h_50107770 : b < 50107770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4828 b hb (by omega) (by omega)
        else
          if h_50107790 : b < 50107790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4829 b hb (by omega) (by omega)
          else
            if h_50107800 : b < 50107800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4831 b hb (by omega) (by omega)
      else
        if h_50107840 : b < 50107840 then
          if h_50107820 : b < 50107820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4832 b hb (by omega) (by omega)
          else
            if h_50107830 : b < 50107830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4834 b hb (by omega) (by omega)
        else
          if h_50107850 : b < 50107850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4835 b hb (by omega) (by omega)
          else
            if h_50107860 : b < 50107860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4837 b hb (by omega) (by omega)
    else
      if h_50107930 : b < 50107930 then
        if h_50107900 : b < 50107900 then
          if h_50107880 : b < 50107880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4838 b hb (by omega) (by omega)
          else
            if h_50107890 : b < 50107890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4840 b hb (by omega) (by omega)
        else
          if h_50107910 : b < 50107910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4841 b hb (by omega) (by omega)
          else
            if h_50107920 : b < 50107920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4843 b hb (by omega) (by omega)
      else
        if h_50107960 : b < 50107960 then
          if h_50107940 : b < 50107940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4844 b hb (by omega) (by omega)
          else
            if h_50107950 : b < 50107950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4846 b hb (by omega) (by omega)
        else
          if h_50107980 : b < 50107980 then
            if h_50107970 : b < 50107970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4848 b hb (by omega) (by omega)
          else
            if h_50107990 : b < 50107990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp02_k4850 b hb (by omega) (by omega)
