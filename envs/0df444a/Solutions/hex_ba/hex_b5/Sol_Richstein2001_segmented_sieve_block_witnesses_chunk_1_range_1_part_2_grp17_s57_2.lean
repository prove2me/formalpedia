-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s57
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:41:53.972783+00:00
-- url     : https://prove2.me/submissions/4a6a93cc-e9d4-4baa-9ce3-8dfa2d9e1564

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d3.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2801
import Theorems.hex_4c.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2802
import Theorems.hex_7c.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2803
import Theorems.hex_c1.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2804
import Theorems.hex_e0.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2805
import Theorems.hex_0a.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2806
import Theorems.hex_7b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2807
import Theorems.hex_d7.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2808
import Theorems.hex_5b.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2809
import Theorems.hex_33.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2810
import Theorems.hex_c5.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2811
import Theorems.hex_0d.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2812
import Theorems.hex_29.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2813
import Theorems.hex_4a.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2814
import Theorems.hex_b2.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2815
import Theorems.hex_7e.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2816
import Theorems.hex_bc.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2817
import Theorems.hex_9a.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2818
import Theorems.hex_f4.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2819
import Theorems.hex_f3.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2820
import Theorems.hex_15.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2821
import Theorems.hex_a2.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2822
import Theorems.hex_2d.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2823
import Theorems.hex_ea.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2824
import Theorems.hex_bb.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2825
import Theorems.hex_15.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2826
import Theorems.hex_2a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2827
import Theorems.hex_7c.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2828
import Theorems.hex_78.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2829
import Theorems.hex_9a.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2830
import Theorems.hex_66.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2831
import Theorems.hex_64.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2832
import Theorems.hex_86.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2833
import Theorems.hex_d2.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2834
import Theorems.hex_cf.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2835
import Theorems.hex_04.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2836
import Theorems.hex_9a.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2837
import Theorems.hex_a5.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2838
import Theorems.hex_9b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2839
import Theorems.hex_ec.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2840
import Theorems.hex_a1.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2841
import Theorems.hex_7b.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2842
import Theorems.hex_8f.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2843
import Theorems.hex_84.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2844
import Theorems.hex_db.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2845
import Theorems.hex_92.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2846
import Theorems.hex_9a.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2847
import Theorems.hex_de.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2848
import Theorems.hex_2b.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2849
import Theorems.hex_54.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2850

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51668000 <= b) (hhi : b < 51668500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51668250 : b < 51668250 then
    if h_51668120 : b < 51668120 then
      if h_51668060 : b < 51668060 then
        if h_51668030 : b < 51668030 then
          if h_51668010 : b < 51668010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2801 b hb (by omega) (by omega)
          else
            if h_51668020 : b < 51668020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2802 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2803 b hb (by omega) (by omega)
        else
          if h_51668040 : b < 51668040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2804 b hb (by omega) (by omega)
          else
            if h_51668050 : b < 51668050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2805 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2806 b hb (by omega) (by omega)
      else
        if h_51668090 : b < 51668090 then
          if h_51668070 : b < 51668070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2807 b hb (by omega) (by omega)
          else
            if h_51668080 : b < 51668080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2808 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2809 b hb (by omega) (by omega)
        else
          if h_51668100 : b < 51668100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2810 b hb (by omega) (by omega)
          else
            if h_51668110 : b < 51668110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2811 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2812 b hb (by omega) (by omega)
    else
      if h_51668180 : b < 51668180 then
        if h_51668150 : b < 51668150 then
          if h_51668130 : b < 51668130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2813 b hb (by omega) (by omega)
          else
            if h_51668140 : b < 51668140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2814 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2815 b hb (by omega) (by omega)
        else
          if h_51668160 : b < 51668160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2816 b hb (by omega) (by omega)
          else
            if h_51668170 : b < 51668170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2817 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2818 b hb (by omega) (by omega)
      else
        if h_51668210 : b < 51668210 then
          if h_51668190 : b < 51668190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2819 b hb (by omega) (by omega)
          else
            if h_51668200 : b < 51668200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2820 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2821 b hb (by omega) (by omega)
        else
          if h_51668230 : b < 51668230 then
            if h_51668220 : b < 51668220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2822 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2823 b hb (by omega) (by omega)
          else
            if h_51668240 : b < 51668240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2824 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2825 b hb (by omega) (by omega)
  else
    if h_51668370 : b < 51668370 then
      if h_51668310 : b < 51668310 then
        if h_51668280 : b < 51668280 then
          if h_51668260 : b < 51668260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2826 b hb (by omega) (by omega)
          else
            if h_51668270 : b < 51668270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2827 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2828 b hb (by omega) (by omega)
        else
          if h_51668290 : b < 51668290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2829 b hb (by omega) (by omega)
          else
            if h_51668300 : b < 51668300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2830 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2831 b hb (by omega) (by omega)
      else
        if h_51668340 : b < 51668340 then
          if h_51668320 : b < 51668320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2832 b hb (by omega) (by omega)
          else
            if h_51668330 : b < 51668330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2833 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2834 b hb (by omega) (by omega)
        else
          if h_51668350 : b < 51668350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2835 b hb (by omega) (by omega)
          else
            if h_51668360 : b < 51668360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2836 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2837 b hb (by omega) (by omega)
    else
      if h_51668430 : b < 51668430 then
        if h_51668400 : b < 51668400 then
          if h_51668380 : b < 51668380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2838 b hb (by omega) (by omega)
          else
            if h_51668390 : b < 51668390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2839 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2840 b hb (by omega) (by omega)
        else
          if h_51668410 : b < 51668410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2841 b hb (by omega) (by omega)
          else
            if h_51668420 : b < 51668420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2842 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2843 b hb (by omega) (by omega)
      else
        if h_51668460 : b < 51668460 then
          if h_51668440 : b < 51668440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2844 b hb (by omega) (by omega)
          else
            if h_51668450 : b < 51668450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2845 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2846 b hb (by omega) (by omega)
        else
          if h_51668480 : b < 51668480 then
            if h_51668470 : b < 51668470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2847 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2848 b hb (by omega) (by omega)
          else
            if h_51668490 : b < 51668490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2849 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2850 b hb (by omega) (by omega)
