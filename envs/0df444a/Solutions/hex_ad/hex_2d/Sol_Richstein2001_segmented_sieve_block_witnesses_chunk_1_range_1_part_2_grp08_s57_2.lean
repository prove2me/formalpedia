-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_s57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:10:55.243246+00:00
-- url     : https://prove2.me/submissions/163bf3cd-0c47-4989-ae5b-b36cd075c3ee

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_10.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2801
import Theorems.hex_e3.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2802
import Theorems.hex_a7.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2803
import Theorems.hex_8b.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2804
import Theorems.hex_6d.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2805
import Theorems.hex_81.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2806
import Theorems.hex_b0.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2807
import Theorems.hex_8a.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2808
import Theorems.hex_67.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2809
import Theorems.hex_7e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2810
import Theorems.hex_77.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2811
import Theorems.hex_11.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2812
import Theorems.hex_f4.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2813
import Theorems.hex_7c.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2814
import Theorems.hex_f4.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2815
import Theorems.hex_dc.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2816
import Theorems.hex_57.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2817
import Theorems.hex_62.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2818
import Theorems.hex_84.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2819
import Theorems.hex_87.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2820
import Theorems.hex_57.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2821
import Theorems.hex_e3.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2822
import Theorems.hex_7d.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2823
import Theorems.hex_e7.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2824
import Theorems.hex_28.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2825
import Theorems.hex_0f.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2826
import Theorems.hex_87.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2827
import Theorems.hex_34.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2828
import Theorems.hex_bf.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2829
import Theorems.hex_01.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2830
import Theorems.hex_80.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2831
import Theorems.hex_6a.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2832
import Theorems.hex_43.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2833
import Theorems.hex_fe.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2834
import Theorems.hex_46.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2835
import Theorems.hex_ef.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2836
import Theorems.hex_00.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2837
import Theorems.hex_be.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2838
import Theorems.hex_1c.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2839
import Theorems.hex_6f.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2840
import Theorems.hex_c1.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2841
import Theorems.hex_60.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2842
import Theorems.hex_5d.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2843
import Theorems.hex_1c.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2844
import Theorems.hex_6a.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2845
import Theorems.hex_96.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2846
import Theorems.hex_40.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2847
import Theorems.hex_82.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2848
import Theorems.hex_a3.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2849
import Theorems.hex_7b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51308000 <= b) (hhi : b < 51308500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51308250 : b < 51308250 then
    if h_51308120 : b < 51308120 then
      if h_51308060 : b < 51308060 then
        if h_51308030 : b < 51308030 then
          if h_51308010 : b < 51308010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2801 b hb (by omega) (by omega)
          else
            if h_51308020 : b < 51308020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2803 b hb (by omega) (by omega)
        else
          if h_51308040 : b < 51308040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2804 b hb (by omega) (by omega)
          else
            if h_51308050 : b < 51308050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2806 b hb (by omega) (by omega)
      else
        if h_51308090 : b < 51308090 then
          if h_51308070 : b < 51308070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2807 b hb (by omega) (by omega)
          else
            if h_51308080 : b < 51308080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2809 b hb (by omega) (by omega)
        else
          if h_51308100 : b < 51308100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2810 b hb (by omega) (by omega)
          else
            if h_51308110 : b < 51308110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2812 b hb (by omega) (by omega)
    else
      if h_51308180 : b < 51308180 then
        if h_51308150 : b < 51308150 then
          if h_51308130 : b < 51308130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2813 b hb (by omega) (by omega)
          else
            if h_51308140 : b < 51308140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2815 b hb (by omega) (by omega)
        else
          if h_51308160 : b < 51308160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2816 b hb (by omega) (by omega)
          else
            if h_51308170 : b < 51308170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2818 b hb (by omega) (by omega)
      else
        if h_51308210 : b < 51308210 then
          if h_51308190 : b < 51308190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2819 b hb (by omega) (by omega)
          else
            if h_51308200 : b < 51308200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2821 b hb (by omega) (by omega)
        else
          if h_51308230 : b < 51308230 then
            if h_51308220 : b < 51308220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2823 b hb (by omega) (by omega)
          else
            if h_51308240 : b < 51308240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2825 b hb (by omega) (by omega)
  else
    if h_51308370 : b < 51308370 then
      if h_51308310 : b < 51308310 then
        if h_51308280 : b < 51308280 then
          if h_51308260 : b < 51308260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2826 b hb (by omega) (by omega)
          else
            if h_51308270 : b < 51308270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2828 b hb (by omega) (by omega)
        else
          if h_51308290 : b < 51308290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2829 b hb (by omega) (by omega)
          else
            if h_51308300 : b < 51308300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2831 b hb (by omega) (by omega)
      else
        if h_51308340 : b < 51308340 then
          if h_51308320 : b < 51308320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2832 b hb (by omega) (by omega)
          else
            if h_51308330 : b < 51308330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2834 b hb (by omega) (by omega)
        else
          if h_51308350 : b < 51308350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2835 b hb (by omega) (by omega)
          else
            if h_51308360 : b < 51308360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2837 b hb (by omega) (by omega)
    else
      if h_51308430 : b < 51308430 then
        if h_51308400 : b < 51308400 then
          if h_51308380 : b < 51308380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2838 b hb (by omega) (by omega)
          else
            if h_51308390 : b < 51308390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2840 b hb (by omega) (by omega)
        else
          if h_51308410 : b < 51308410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2841 b hb (by omega) (by omega)
          else
            if h_51308420 : b < 51308420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2843 b hb (by omega) (by omega)
      else
        if h_51308460 : b < 51308460 then
          if h_51308440 : b < 51308440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2844 b hb (by omega) (by omega)
          else
            if h_51308450 : b < 51308450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2846 b hb (by omega) (by omega)
        else
          if h_51308480 : b < 51308480 then
            if h_51308470 : b < 51308470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2848 b hb (by omega) (by omega)
          else
            if h_51308490 : b < 51308490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp08_k2850 b hb (by omega) (by omega)
