-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_s58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:04:51.646493+00:00
-- url     : https://prove2.me/submissions/882ab51f-0d30-49c3-87cf-acae3cc07882

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_84.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2851
import Theorems.hex_fe.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2852
import Theorems.hex_5e.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2853
import Theorems.hex_f6.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2854
import Theorems.hex_0e.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2855
import Theorems.hex_9a.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2856
import Theorems.hex_e3.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2857
import Theorems.hex_01.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2858
import Theorems.hex_f8.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2859
import Theorems.hex_4a.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2860
import Theorems.hex_ed.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2861
import Theorems.hex_66.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2862
import Theorems.hex_66.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2863
import Theorems.hex_58.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2864
import Theorems.hex_d5.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2865
import Theorems.hex_cb.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2866
import Theorems.hex_e6.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2867
import Theorems.hex_1a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2868
import Theorems.hex_34.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2869
import Theorems.hex_c7.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2870
import Theorems.hex_4a.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2871
import Theorems.hex_51.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2872
import Theorems.hex_ea.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2873
import Theorems.hex_66.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2874
import Theorems.hex_08.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2875
import Theorems.hex_6c.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2876
import Theorems.hex_3d.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2877
import Theorems.hex_43.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2878
import Theorems.hex_79.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2879
import Theorems.hex_2a.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2880
import Theorems.hex_26.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2881
import Theorems.hex_b0.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2882
import Theorems.hex_c2.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2883
import Theorems.hex_11.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2884
import Theorems.hex_fb.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2885
import Theorems.hex_30.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2886
import Theorems.hex_15.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2887
import Theorems.hex_cb.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2888
import Theorems.hex_a8.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2889
import Theorems.hex_ea.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2890
import Theorems.hex_e1.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2891
import Theorems.hex_d1.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2892
import Theorems.hex_40.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2893
import Theorems.hex_14.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2894
import Theorems.hex_a3.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2895
import Theorems.hex_f5.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2896
import Theorems.hex_d7.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2897
import Theorems.hex_7e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2898
import Theorems.hex_48.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2899
import Theorems.hex_88.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51228500 <= b) (hhi : b < 51229000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51228750 : b < 51228750 then
    if h_51228620 : b < 51228620 then
      if h_51228560 : b < 51228560 then
        if h_51228530 : b < 51228530 then
          if h_51228510 : b < 51228510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2851 b hb (by omega) (by omega)
          else
            if h_51228520 : b < 51228520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2853 b hb (by omega) (by omega)
        else
          if h_51228540 : b < 51228540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2854 b hb (by omega) (by omega)
          else
            if h_51228550 : b < 51228550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2856 b hb (by omega) (by omega)
      else
        if h_51228590 : b < 51228590 then
          if h_51228570 : b < 51228570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2857 b hb (by omega) (by omega)
          else
            if h_51228580 : b < 51228580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2859 b hb (by omega) (by omega)
        else
          if h_51228600 : b < 51228600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2860 b hb (by omega) (by omega)
          else
            if h_51228610 : b < 51228610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2862 b hb (by omega) (by omega)
    else
      if h_51228680 : b < 51228680 then
        if h_51228650 : b < 51228650 then
          if h_51228630 : b < 51228630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2863 b hb (by omega) (by omega)
          else
            if h_51228640 : b < 51228640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2865 b hb (by omega) (by omega)
        else
          if h_51228660 : b < 51228660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2866 b hb (by omega) (by omega)
          else
            if h_51228670 : b < 51228670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2868 b hb (by omega) (by omega)
      else
        if h_51228710 : b < 51228710 then
          if h_51228690 : b < 51228690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2869 b hb (by omega) (by omega)
          else
            if h_51228700 : b < 51228700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2871 b hb (by omega) (by omega)
        else
          if h_51228730 : b < 51228730 then
            if h_51228720 : b < 51228720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2873 b hb (by omega) (by omega)
          else
            if h_51228740 : b < 51228740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2875 b hb (by omega) (by omega)
  else
    if h_51228870 : b < 51228870 then
      if h_51228810 : b < 51228810 then
        if h_51228780 : b < 51228780 then
          if h_51228760 : b < 51228760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2876 b hb (by omega) (by omega)
          else
            if h_51228770 : b < 51228770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2878 b hb (by omega) (by omega)
        else
          if h_51228790 : b < 51228790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2879 b hb (by omega) (by omega)
          else
            if h_51228800 : b < 51228800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2881 b hb (by omega) (by omega)
      else
        if h_51228840 : b < 51228840 then
          if h_51228820 : b < 51228820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2882 b hb (by omega) (by omega)
          else
            if h_51228830 : b < 51228830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2884 b hb (by omega) (by omega)
        else
          if h_51228850 : b < 51228850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2885 b hb (by omega) (by omega)
          else
            if h_51228860 : b < 51228860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2887 b hb (by omega) (by omega)
    else
      if h_51228930 : b < 51228930 then
        if h_51228900 : b < 51228900 then
          if h_51228880 : b < 51228880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2888 b hb (by omega) (by omega)
          else
            if h_51228890 : b < 51228890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2890 b hb (by omega) (by omega)
        else
          if h_51228910 : b < 51228910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2891 b hb (by omega) (by omega)
          else
            if h_51228920 : b < 51228920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2893 b hb (by omega) (by omega)
      else
        if h_51228960 : b < 51228960 then
          if h_51228940 : b < 51228940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2894 b hb (by omega) (by omega)
          else
            if h_51228950 : b < 51228950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2896 b hb (by omega) (by omega)
        else
          if h_51228980 : b < 51228980 then
            if h_51228970 : b < 51228970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2898 b hb (by omega) (by omega)
          else
            if h_51228990 : b < 51228990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp06_k2900 b hb (by omega) (by omega)
