-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s59
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:41:53.926651+00:00
-- url     : https://prove2.me/submissions/3fec7cb2-79b3-4364-bd12-e6860d2d2f4c

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8f.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2901
import Theorems.hex_01.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2902
import Theorems.hex_f7.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2903
import Theorems.hex_57.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2904
import Theorems.hex_69.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2905
import Theorems.hex_4e.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2906
import Theorems.hex_c3.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2907
import Theorems.hex_74.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2908
import Theorems.hex_36.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2909
import Theorems.hex_53.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2910
import Theorems.hex_4f.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2911
import Theorems.hex_d2.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2912
import Theorems.hex_27.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2913
import Theorems.hex_5f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2914
import Theorems.hex_e9.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2915
import Theorems.hex_1d.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2916
import Theorems.hex_66.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2917
import Theorems.hex_00.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2918
import Theorems.hex_2e.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2919
import Theorems.hex_54.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2920
import Theorems.hex_84.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2921
import Theorems.hex_38.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2922
import Theorems.hex_a6.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2923
import Theorems.hex_ab.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2924
import Theorems.hex_4e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2925
import Theorems.hex_85.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2926
import Theorems.hex_0a.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2927
import Theorems.hex_e4.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2928
import Theorems.hex_7c.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2929
import Theorems.hex_e6.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2930
import Theorems.hex_5d.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2931
import Theorems.hex_7b.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2932
import Theorems.hex_96.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2933
import Theorems.hex_75.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2934
import Theorems.hex_5f.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2935
import Theorems.hex_6f.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2936
import Theorems.hex_a3.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2937
import Theorems.hex_10.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2938
import Theorems.hex_d2.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2939
import Theorems.hex_e7.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2940
import Theorems.hex_fa.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2941
import Theorems.hex_54.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2942
import Theorems.hex_e1.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2943
import Theorems.hex_ce.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2944
import Theorems.hex_a9.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2945
import Theorems.hex_de.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2946
import Theorems.hex_d1.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2947
import Theorems.hex_06.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2948
import Theorems.hex_43.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2949
import Theorems.hex_ec.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51669000 <= b) (hhi : b < 51669500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51669250 : b < 51669250 then
    if h_51669120 : b < 51669120 then
      if h_51669060 : b < 51669060 then
        if h_51669030 : b < 51669030 then
          if h_51669010 : b < 51669010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2901 b hb (by omega) (by omega)
          else
            if h_51669020 : b < 51669020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2903 b hb (by omega) (by omega)
        else
          if h_51669040 : b < 51669040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2904 b hb (by omega) (by omega)
          else
            if h_51669050 : b < 51669050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2906 b hb (by omega) (by omega)
      else
        if h_51669090 : b < 51669090 then
          if h_51669070 : b < 51669070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2907 b hb (by omega) (by omega)
          else
            if h_51669080 : b < 51669080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2909 b hb (by omega) (by omega)
        else
          if h_51669100 : b < 51669100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2910 b hb (by omega) (by omega)
          else
            if h_51669110 : b < 51669110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2912 b hb (by omega) (by omega)
    else
      if h_51669180 : b < 51669180 then
        if h_51669150 : b < 51669150 then
          if h_51669130 : b < 51669130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2913 b hb (by omega) (by omega)
          else
            if h_51669140 : b < 51669140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2915 b hb (by omega) (by omega)
        else
          if h_51669160 : b < 51669160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2916 b hb (by omega) (by omega)
          else
            if h_51669170 : b < 51669170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2918 b hb (by omega) (by omega)
      else
        if h_51669210 : b < 51669210 then
          if h_51669190 : b < 51669190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2919 b hb (by omega) (by omega)
          else
            if h_51669200 : b < 51669200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2921 b hb (by omega) (by omega)
        else
          if h_51669230 : b < 51669230 then
            if h_51669220 : b < 51669220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2923 b hb (by omega) (by omega)
          else
            if h_51669240 : b < 51669240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2925 b hb (by omega) (by omega)
  else
    if h_51669370 : b < 51669370 then
      if h_51669310 : b < 51669310 then
        if h_51669280 : b < 51669280 then
          if h_51669260 : b < 51669260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2926 b hb (by omega) (by omega)
          else
            if h_51669270 : b < 51669270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2928 b hb (by omega) (by omega)
        else
          if h_51669290 : b < 51669290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2929 b hb (by omega) (by omega)
          else
            if h_51669300 : b < 51669300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2931 b hb (by omega) (by omega)
      else
        if h_51669340 : b < 51669340 then
          if h_51669320 : b < 51669320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2932 b hb (by omega) (by omega)
          else
            if h_51669330 : b < 51669330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2934 b hb (by omega) (by omega)
        else
          if h_51669350 : b < 51669350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2935 b hb (by omega) (by omega)
          else
            if h_51669360 : b < 51669360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2937 b hb (by omega) (by omega)
    else
      if h_51669430 : b < 51669430 then
        if h_51669400 : b < 51669400 then
          if h_51669380 : b < 51669380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2938 b hb (by omega) (by omega)
          else
            if h_51669390 : b < 51669390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2940 b hb (by omega) (by omega)
        else
          if h_51669410 : b < 51669410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2941 b hb (by omega) (by omega)
          else
            if h_51669420 : b < 51669420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2943 b hb (by omega) (by omega)
      else
        if h_51669460 : b < 51669460 then
          if h_51669440 : b < 51669440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2944 b hb (by omega) (by omega)
          else
            if h_51669450 : b < 51669450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2946 b hb (by omega) (by omega)
        else
          if h_51669480 : b < 51669480 then
            if h_51669470 : b < 51669470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2948 b hb (by omega) (by omega)
          else
            if h_51669490 : b < 51669490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2950 b hb (by omega) (by omega)
