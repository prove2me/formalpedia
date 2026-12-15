-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_s77
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:44:33.678388+00:00
-- url     : https://prove2.me/submissions/29edace2-08f1-4196-b47f-b242a56ce4df

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_5e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3801
import Theorems.hex_c7.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3802
import Theorems.hex_7e.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3803
import Theorems.hex_67.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3804
import Theorems.hex_8c.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3805
import Theorems.hex_84.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3806
import Theorems.hex_69.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3807
import Theorems.hex_ed.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3808
import Theorems.hex_d7.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3809
import Theorems.hex_8d.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3810
import Theorems.hex_55.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3811
import Theorems.hex_1b.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3812
import Theorems.hex_44.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3813
import Theorems.hex_60.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3814
import Theorems.hex_8f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3815
import Theorems.hex_95.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3816
import Theorems.hex_c8.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3817
import Theorems.hex_85.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3818
import Theorems.hex_91.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3819
import Theorems.hex_98.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3820
import Theorems.hex_0e.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3821
import Theorems.hex_73.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3822
import Theorems.hex_5b.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3823
import Theorems.hex_ee.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3824
import Theorems.hex_30.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3825
import Theorems.hex_a0.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3826
import Theorems.hex_71.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3827
import Theorems.hex_a7.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3828
import Theorems.hex_ba.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3829
import Theorems.hex_74.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3830
import Theorems.hex_4a.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3831
import Theorems.hex_bd.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3832
import Theorems.hex_f5.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3833
import Theorems.hex_e9.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3834
import Theorems.hex_bb.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3835
import Theorems.hex_3f.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3836
import Theorems.hex_b3.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3837
import Theorems.hex_ca.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3838
import Theorems.hex_d4.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3839
import Theorems.hex_2b.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3840
import Theorems.hex_ad.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3841
import Theorems.hex_dc.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3842
import Theorems.hex_9b.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3843
import Theorems.hex_a2.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3844
import Theorems.hex_91.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3845
import Theorems.hex_92.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3846
import Theorems.hex_90.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3847
import Theorems.hex_b3.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3848
import Theorems.hex_87.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3849
import Theorems.hex_e8.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50840000 <= b) (hhi : b < 50840500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50840250 : b < 50840250 then
    if h_50840120 : b < 50840120 then
      if h_50840060 : b < 50840060 then
        if h_50840030 : b < 50840030 then
          if h_50840010 : b < 50840010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3801 b hb (by omega) (by omega)
          else
            if h_50840020 : b < 50840020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3803 b hb (by omega) (by omega)
        else
          if h_50840040 : b < 50840040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3804 b hb (by omega) (by omega)
          else
            if h_50840050 : b < 50840050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3806 b hb (by omega) (by omega)
      else
        if h_50840090 : b < 50840090 then
          if h_50840070 : b < 50840070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3807 b hb (by omega) (by omega)
          else
            if h_50840080 : b < 50840080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3809 b hb (by omega) (by omega)
        else
          if h_50840100 : b < 50840100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3810 b hb (by omega) (by omega)
          else
            if h_50840110 : b < 50840110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3812 b hb (by omega) (by omega)
    else
      if h_50840180 : b < 50840180 then
        if h_50840150 : b < 50840150 then
          if h_50840130 : b < 50840130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3813 b hb (by omega) (by omega)
          else
            if h_50840140 : b < 50840140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3815 b hb (by omega) (by omega)
        else
          if h_50840160 : b < 50840160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3816 b hb (by omega) (by omega)
          else
            if h_50840170 : b < 50840170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3818 b hb (by omega) (by omega)
      else
        if h_50840210 : b < 50840210 then
          if h_50840190 : b < 50840190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3819 b hb (by omega) (by omega)
          else
            if h_50840200 : b < 50840200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3821 b hb (by omega) (by omega)
        else
          if h_50840230 : b < 50840230 then
            if h_50840220 : b < 50840220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3823 b hb (by omega) (by omega)
          else
            if h_50840240 : b < 50840240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3825 b hb (by omega) (by omega)
  else
    if h_50840370 : b < 50840370 then
      if h_50840310 : b < 50840310 then
        if h_50840280 : b < 50840280 then
          if h_50840260 : b < 50840260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3826 b hb (by omega) (by omega)
          else
            if h_50840270 : b < 50840270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3828 b hb (by omega) (by omega)
        else
          if h_50840290 : b < 50840290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3829 b hb (by omega) (by omega)
          else
            if h_50840300 : b < 50840300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3831 b hb (by omega) (by omega)
      else
        if h_50840340 : b < 50840340 then
          if h_50840320 : b < 50840320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3832 b hb (by omega) (by omega)
          else
            if h_50840330 : b < 50840330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3834 b hb (by omega) (by omega)
        else
          if h_50840350 : b < 50840350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3835 b hb (by omega) (by omega)
          else
            if h_50840360 : b < 50840360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3837 b hb (by omega) (by omega)
    else
      if h_50840430 : b < 50840430 then
        if h_50840400 : b < 50840400 then
          if h_50840380 : b < 50840380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3838 b hb (by omega) (by omega)
          else
            if h_50840390 : b < 50840390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3840 b hb (by omega) (by omega)
        else
          if h_50840410 : b < 50840410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3841 b hb (by omega) (by omega)
          else
            if h_50840420 : b < 50840420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3843 b hb (by omega) (by omega)
      else
        if h_50840460 : b < 50840460 then
          if h_50840440 : b < 50840440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3844 b hb (by omega) (by omega)
          else
            if h_50840450 : b < 50840450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3846 b hb (by omega) (by omega)
        else
          if h_50840480 : b < 50840480 then
            if h_50840470 : b < 50840470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3848 b hb (by omega) (by omega)
          else
            if h_50840490 : b < 50840490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp17_k3850 b hb (by omega) (by omega)
