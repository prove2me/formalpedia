-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:29:03.109176+00:00
-- url     : https://prove2.me/submissions/e570ee3f-41c7-40d2-925d-9a50bcaa3170

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_85.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2801
import Theorems.hex_22.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2802
import Theorems.hex_fa.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2803
import Theorems.hex_f1.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2804
import Theorems.hex_ae.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2805
import Theorems.hex_8b.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2806
import Theorems.hex_91.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2807
import Theorems.hex_de.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2808
import Theorems.hex_54.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2809
import Theorems.hex_10.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2810
import Theorems.hex_6a.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2811
import Theorems.hex_b5.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2812
import Theorems.hex_23.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2813
import Theorems.hex_d2.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2814
import Theorems.hex_65.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2815
import Theorems.hex_62.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2816
import Theorems.hex_b1.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2817
import Theorems.hex_51.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2818
import Theorems.hex_22.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2819
import Theorems.hex_db.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2820
import Theorems.hex_f4.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2821
import Theorems.hex_b6.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2822
import Theorems.hex_e1.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2823
import Theorems.hex_30.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2824
import Theorems.hex_19.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2825
import Theorems.hex_32.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2826
import Theorems.hex_8c.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2827
import Theorems.hex_86.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2828
import Theorems.hex_e5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2829
import Theorems.hex_e2.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2830
import Theorems.hex_a0.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2831
import Theorems.hex_32.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2832
import Theorems.hex_e8.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2833
import Theorems.hex_fe.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2834
import Theorems.hex_c8.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2835
import Theorems.hex_25.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2836
import Theorems.hex_07.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2837
import Theorems.hex_11.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2838
import Theorems.hex_4d.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2839
import Theorems.hex_37.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2840
import Theorems.hex_dd.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2841
import Theorems.hex_97.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2842
import Theorems.hex_4a.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2843
import Theorems.hex_02.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2844
import Theorems.hex_e1.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2845
import Theorems.hex_6a.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2846
import Theorems.hex_dc.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2847
import Theorems.hex_0e.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2848
import Theorems.hex_42.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2849
import Theorems.hex_41.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51548000 <= b) (hhi : b < 51548500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51548250 : b < 51548250 then
    if h_51548120 : b < 51548120 then
      if h_51548060 : b < 51548060 then
        if h_51548030 : b < 51548030 then
          if h_51548010 : b < 51548010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2801 b hb (by omega) (by omega)
          else
            if h_51548020 : b < 51548020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2803 b hb (by omega) (by omega)
        else
          if h_51548040 : b < 51548040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2804 b hb (by omega) (by omega)
          else
            if h_51548050 : b < 51548050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2806 b hb (by omega) (by omega)
      else
        if h_51548090 : b < 51548090 then
          if h_51548070 : b < 51548070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2807 b hb (by omega) (by omega)
          else
            if h_51548080 : b < 51548080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2809 b hb (by omega) (by omega)
        else
          if h_51548100 : b < 51548100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2810 b hb (by omega) (by omega)
          else
            if h_51548110 : b < 51548110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2812 b hb (by omega) (by omega)
    else
      if h_51548180 : b < 51548180 then
        if h_51548150 : b < 51548150 then
          if h_51548130 : b < 51548130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2813 b hb (by omega) (by omega)
          else
            if h_51548140 : b < 51548140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2815 b hb (by omega) (by omega)
        else
          if h_51548160 : b < 51548160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2816 b hb (by omega) (by omega)
          else
            if h_51548170 : b < 51548170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2818 b hb (by omega) (by omega)
      else
        if h_51548210 : b < 51548210 then
          if h_51548190 : b < 51548190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2819 b hb (by omega) (by omega)
          else
            if h_51548200 : b < 51548200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2821 b hb (by omega) (by omega)
        else
          if h_51548230 : b < 51548230 then
            if h_51548220 : b < 51548220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2823 b hb (by omega) (by omega)
          else
            if h_51548240 : b < 51548240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2825 b hb (by omega) (by omega)
  else
    if h_51548370 : b < 51548370 then
      if h_51548310 : b < 51548310 then
        if h_51548280 : b < 51548280 then
          if h_51548260 : b < 51548260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2826 b hb (by omega) (by omega)
          else
            if h_51548270 : b < 51548270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2828 b hb (by omega) (by omega)
        else
          if h_51548290 : b < 51548290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2829 b hb (by omega) (by omega)
          else
            if h_51548300 : b < 51548300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2831 b hb (by omega) (by omega)
      else
        if h_51548340 : b < 51548340 then
          if h_51548320 : b < 51548320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2832 b hb (by omega) (by omega)
          else
            if h_51548330 : b < 51548330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2834 b hb (by omega) (by omega)
        else
          if h_51548350 : b < 51548350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2835 b hb (by omega) (by omega)
          else
            if h_51548360 : b < 51548360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2837 b hb (by omega) (by omega)
    else
      if h_51548430 : b < 51548430 then
        if h_51548400 : b < 51548400 then
          if h_51548380 : b < 51548380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2838 b hb (by omega) (by omega)
          else
            if h_51548390 : b < 51548390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2840 b hb (by omega) (by omega)
        else
          if h_51548410 : b < 51548410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2841 b hb (by omega) (by omega)
          else
            if h_51548420 : b < 51548420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2843 b hb (by omega) (by omega)
      else
        if h_51548460 : b < 51548460 then
          if h_51548440 : b < 51548440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2844 b hb (by omega) (by omega)
          else
            if h_51548450 : b < 51548450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2846 b hb (by omega) (by omega)
        else
          if h_51548480 : b < 51548480 then
            if h_51548470 : b < 51548470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2848 b hb (by omega) (by omega)
          else
            if h_51548490 : b < 51548490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2850 b hb (by omega) (by omega)
