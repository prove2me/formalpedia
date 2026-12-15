-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:56:19.160332+00:00
-- url     : https://prove2.me/submissions/95b02529-0038-4830-aef1-77fcaf7f0745

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d0.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2851
import Theorems.hex_95.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2852
import Theorems.hex_69.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2853
import Theorems.hex_e9.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2854
import Theorems.hex_b6.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2855
import Theorems.hex_96.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2856
import Theorems.hex_0d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2857
import Theorems.hex_30.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2858
import Theorems.hex_a0.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2859
import Theorems.hex_bd.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2860
import Theorems.hex_a8.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2861
import Theorems.hex_e5.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2862
import Theorems.hex_51.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2863
import Theorems.hex_5a.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2864
import Theorems.hex_e6.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2865
import Theorems.hex_2f.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2866
import Theorems.hex_d7.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2867
import Theorems.hex_6b.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2868
import Theorems.hex_5c.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2869
import Theorems.hex_62.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2870
import Theorems.hex_e6.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2871
import Theorems.hex_12.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2872
import Theorems.hex_11.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2873
import Theorems.hex_94.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2874
import Theorems.hex_d7.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2875
import Theorems.hex_eb.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2876
import Theorems.hex_6d.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2877
import Theorems.hex_7a.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2878
import Theorems.hex_a3.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2879
import Theorems.hex_09.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2880
import Theorems.hex_f6.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2881
import Theorems.hex_b2.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2882
import Theorems.hex_7a.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2883
import Theorems.hex_fc.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2884
import Theorems.hex_b0.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2885
import Theorems.hex_8e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2886
import Theorems.hex_68.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2887
import Theorems.hex_d8.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2888
import Theorems.hex_74.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2889
import Theorems.hex_74.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2890
import Theorems.hex_7e.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2891
import Theorems.hex_19.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2892
import Theorems.hex_32.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2893
import Theorems.hex_9e.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2894
import Theorems.hex_8f.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2895
import Theorems.hex_d4.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2896
import Theorems.hex_1b.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2897
import Theorems.hex_1d.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2898
import Theorems.hex_88.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2899
import Theorems.hex_dd.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50929500 <= b) (hhi : b < 50930000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50929750 : b < 50929750 then
    if h_50929620 : b < 50929620 then
      if h_50929560 : b < 50929560 then
        if h_50929530 : b < 50929530 then
          if h_50929510 : b < 50929510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2851 b hb (by omega) (by omega)
          else
            if h_50929520 : b < 50929520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2853 b hb (by omega) (by omega)
        else
          if h_50929540 : b < 50929540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2854 b hb (by omega) (by omega)
          else
            if h_50929550 : b < 50929550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2856 b hb (by omega) (by omega)
      else
        if h_50929590 : b < 50929590 then
          if h_50929570 : b < 50929570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2857 b hb (by omega) (by omega)
          else
            if h_50929580 : b < 50929580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2859 b hb (by omega) (by omega)
        else
          if h_50929600 : b < 50929600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2860 b hb (by omega) (by omega)
          else
            if h_50929610 : b < 50929610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2862 b hb (by omega) (by omega)
    else
      if h_50929680 : b < 50929680 then
        if h_50929650 : b < 50929650 then
          if h_50929630 : b < 50929630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2863 b hb (by omega) (by omega)
          else
            if h_50929640 : b < 50929640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2865 b hb (by omega) (by omega)
        else
          if h_50929660 : b < 50929660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2866 b hb (by omega) (by omega)
          else
            if h_50929670 : b < 50929670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2868 b hb (by omega) (by omega)
      else
        if h_50929710 : b < 50929710 then
          if h_50929690 : b < 50929690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2869 b hb (by omega) (by omega)
          else
            if h_50929700 : b < 50929700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2871 b hb (by omega) (by omega)
        else
          if h_50929730 : b < 50929730 then
            if h_50929720 : b < 50929720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2873 b hb (by omega) (by omega)
          else
            if h_50929740 : b < 50929740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2875 b hb (by omega) (by omega)
  else
    if h_50929870 : b < 50929870 then
      if h_50929810 : b < 50929810 then
        if h_50929780 : b < 50929780 then
          if h_50929760 : b < 50929760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2876 b hb (by omega) (by omega)
          else
            if h_50929770 : b < 50929770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2878 b hb (by omega) (by omega)
        else
          if h_50929790 : b < 50929790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2879 b hb (by omega) (by omega)
          else
            if h_50929800 : b < 50929800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2881 b hb (by omega) (by omega)
      else
        if h_50929840 : b < 50929840 then
          if h_50929820 : b < 50929820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2882 b hb (by omega) (by omega)
          else
            if h_50929830 : b < 50929830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2884 b hb (by omega) (by omega)
        else
          if h_50929850 : b < 50929850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2885 b hb (by omega) (by omega)
          else
            if h_50929860 : b < 50929860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2887 b hb (by omega) (by omega)
    else
      if h_50929930 : b < 50929930 then
        if h_50929900 : b < 50929900 then
          if h_50929880 : b < 50929880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2888 b hb (by omega) (by omega)
          else
            if h_50929890 : b < 50929890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2890 b hb (by omega) (by omega)
        else
          if h_50929910 : b < 50929910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2891 b hb (by omega) (by omega)
          else
            if h_50929920 : b < 50929920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2893 b hb (by omega) (by omega)
      else
        if h_50929960 : b < 50929960 then
          if h_50929940 : b < 50929940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2894 b hb (by omega) (by omega)
          else
            if h_50929950 : b < 50929950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2896 b hb (by omega) (by omega)
        else
          if h_50929980 : b < 50929980 then
            if h_50929970 : b < 50929970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2898 b hb (by omega) (by omega)
          else
            if h_50929990 : b < 50929990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k2900 b hb (by omega) (by omega)
