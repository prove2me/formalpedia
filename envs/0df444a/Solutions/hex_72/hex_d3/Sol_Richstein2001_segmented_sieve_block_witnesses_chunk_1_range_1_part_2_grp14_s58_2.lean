-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_s58
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:29:03.115124+00:00
-- url     : https://prove2.me/submissions/e47c54ee-86f5-4e9b-bc93-14566fb03ea3

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_54.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2851
import Theorems.hex_54.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2852
import Theorems.hex_ac.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2853
import Theorems.hex_e7.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2854
import Theorems.hex_e6.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2855
import Theorems.hex_91.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2856
import Theorems.hex_22.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2857
import Theorems.hex_26.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2858
import Theorems.hex_70.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2859
import Theorems.hex_f7.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2860
import Theorems.hex_e6.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2861
import Theorems.hex_2b.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2862
import Theorems.hex_9b.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2863
import Theorems.hex_1d.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2864
import Theorems.hex_56.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2865
import Theorems.hex_3e.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2866
import Theorems.hex_9d.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2867
import Theorems.hex_18.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2868
import Theorems.hex_c2.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2869
import Theorems.hex_2a.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2870
import Theorems.hex_4b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2871
import Theorems.hex_88.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2872
import Theorems.hex_9e.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2873
import Theorems.hex_79.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2874
import Theorems.hex_80.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2875
import Theorems.hex_37.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2876
import Theorems.hex_9d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2877
import Theorems.hex_26.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2878
import Theorems.hex_a1.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2879
import Theorems.hex_ad.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2880
import Theorems.hex_92.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2881
import Theorems.hex_a2.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2882
import Theorems.hex_20.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2883
import Theorems.hex_1f.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2884
import Theorems.hex_dd.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2885
import Theorems.hex_8a.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2886
import Theorems.hex_a2.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2887
import Theorems.hex_1a.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2888
import Theorems.hex_e5.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2889
import Theorems.hex_c8.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2890
import Theorems.hex_9d.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2891
import Theorems.hex_ca.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2892
import Theorems.hex_c7.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2893
import Theorems.hex_1c.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2894
import Theorems.hex_76.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2895
import Theorems.hex_d0.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2896
import Theorems.hex_b9.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2897
import Theorems.hex_0b.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2898
import Theorems.hex_30.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2899
import Theorems.hex_ed.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2900

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51548500 <= b) (hhi : b < 51549000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51548750 : b < 51548750 then
    if h_51548620 : b < 51548620 then
      if h_51548560 : b < 51548560 then
        if h_51548530 : b < 51548530 then
          if h_51548510 : b < 51548510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2851 b hb (by omega) (by omega)
          else
            if h_51548520 : b < 51548520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2852 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2853 b hb (by omega) (by omega)
        else
          if h_51548540 : b < 51548540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2854 b hb (by omega) (by omega)
          else
            if h_51548550 : b < 51548550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2855 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2856 b hb (by omega) (by omega)
      else
        if h_51548590 : b < 51548590 then
          if h_51548570 : b < 51548570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2857 b hb (by omega) (by omega)
          else
            if h_51548580 : b < 51548580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2858 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2859 b hb (by omega) (by omega)
        else
          if h_51548600 : b < 51548600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2860 b hb (by omega) (by omega)
          else
            if h_51548610 : b < 51548610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2861 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2862 b hb (by omega) (by omega)
    else
      if h_51548680 : b < 51548680 then
        if h_51548650 : b < 51548650 then
          if h_51548630 : b < 51548630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2863 b hb (by omega) (by omega)
          else
            if h_51548640 : b < 51548640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2864 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2865 b hb (by omega) (by omega)
        else
          if h_51548660 : b < 51548660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2866 b hb (by omega) (by omega)
          else
            if h_51548670 : b < 51548670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2867 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2868 b hb (by omega) (by omega)
      else
        if h_51548710 : b < 51548710 then
          if h_51548690 : b < 51548690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2869 b hb (by omega) (by omega)
          else
            if h_51548700 : b < 51548700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2870 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2871 b hb (by omega) (by omega)
        else
          if h_51548730 : b < 51548730 then
            if h_51548720 : b < 51548720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2872 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2873 b hb (by omega) (by omega)
          else
            if h_51548740 : b < 51548740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2874 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2875 b hb (by omega) (by omega)
  else
    if h_51548870 : b < 51548870 then
      if h_51548810 : b < 51548810 then
        if h_51548780 : b < 51548780 then
          if h_51548760 : b < 51548760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2876 b hb (by omega) (by omega)
          else
            if h_51548770 : b < 51548770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2877 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2878 b hb (by omega) (by omega)
        else
          if h_51548790 : b < 51548790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2879 b hb (by omega) (by omega)
          else
            if h_51548800 : b < 51548800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2880 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2881 b hb (by omega) (by omega)
      else
        if h_51548840 : b < 51548840 then
          if h_51548820 : b < 51548820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2882 b hb (by omega) (by omega)
          else
            if h_51548830 : b < 51548830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2883 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2884 b hb (by omega) (by omega)
        else
          if h_51548850 : b < 51548850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2885 b hb (by omega) (by omega)
          else
            if h_51548860 : b < 51548860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2886 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2887 b hb (by omega) (by omega)
    else
      if h_51548930 : b < 51548930 then
        if h_51548900 : b < 51548900 then
          if h_51548880 : b < 51548880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2888 b hb (by omega) (by omega)
          else
            if h_51548890 : b < 51548890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2889 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2890 b hb (by omega) (by omega)
        else
          if h_51548910 : b < 51548910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2891 b hb (by omega) (by omega)
          else
            if h_51548920 : b < 51548920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2892 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2893 b hb (by omega) (by omega)
      else
        if h_51548960 : b < 51548960 then
          if h_51548940 : b < 51548940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2894 b hb (by omega) (by omega)
          else
            if h_51548950 : b < 51548950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2895 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2896 b hb (by omega) (by omega)
        else
          if h_51548980 : b < 51548980 then
            if h_51548970 : b < 51548970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2897 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2898 b hb (by omega) (by omega)
          else
            if h_51548990 : b < 51548990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2899 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp14_k2900 b hb (by omega) (by omega)
