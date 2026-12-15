-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:57:38.04961+00:00
-- url     : https://prove2.me/submissions/c13800fc-4cb1-4d7b-ac1c-e023a9039673

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_90.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0901
import Theorems.hex_8c.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0902
import Theorems.hex_37.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0903
import Theorems.hex_7b.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0904
import Theorems.hex_22.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0905
import Theorems.hex_2d.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0906
import Theorems.hex_c1.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0907
import Theorems.hex_6a.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0908
import Theorems.hex_18.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0909
import Theorems.hex_d7.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0910
import Theorems.hex_3a.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0911
import Theorems.hex_79.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0912
import Theorems.hex_61.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0913
import Theorems.hex_cd.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0914
import Theorems.hex_d2.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0915
import Theorems.hex_17.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0916
import Theorems.hex_33.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0917
import Theorems.hex_ad.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0918
import Theorems.hex_f1.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0919
import Theorems.hex_45.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0920
import Theorems.hex_8d.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0921
import Theorems.hex_03.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0922
import Theorems.hex_9a.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0923
import Theorems.hex_33.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0924
import Theorems.hex_c7.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0925
import Theorems.hex_9a.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0926
import Theorems.hex_65.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0927
import Theorems.hex_88.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0928
import Theorems.hex_2c.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0929
import Theorems.hex_8b.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0930
import Theorems.hex_f3.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0931
import Theorems.hex_2c.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0932
import Theorems.hex_62.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0933
import Theorems.hex_43.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0934
import Theorems.hex_74.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0935
import Theorems.hex_53.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0936
import Theorems.hex_4e.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0937
import Theorems.hex_98.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0938
import Theorems.hex_a8.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0939
import Theorems.hex_5f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0940
import Theorems.hex_d9.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0941
import Theorems.hex_d0.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0942
import Theorems.hex_ae.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0943
import Theorems.hex_c4.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0944
import Theorems.hex_c3.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0945
import Theorems.hex_42.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0946
import Theorems.hex_1f.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0947
import Theorems.hex_69.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0948
import Theorems.hex_b9.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0949
import Theorems.hex_68.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50009000 <= b) (hhi : b < 50009500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50009250 : b < 50009250 then
    if h_50009120 : b < 50009120 then
      if h_50009060 : b < 50009060 then
        if h_50009030 : b < 50009030 then
          if h_50009010 : b < 50009010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0901 b hb (by omega) (by omega)
          else
            if h_50009020 : b < 50009020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0903 b hb (by omega) (by omega)
        else
          if h_50009040 : b < 50009040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0904 b hb (by omega) (by omega)
          else
            if h_50009050 : b < 50009050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0906 b hb (by omega) (by omega)
      else
        if h_50009090 : b < 50009090 then
          if h_50009070 : b < 50009070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0907 b hb (by omega) (by omega)
          else
            if h_50009080 : b < 50009080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0909 b hb (by omega) (by omega)
        else
          if h_50009100 : b < 50009100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0910 b hb (by omega) (by omega)
          else
            if h_50009110 : b < 50009110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0912 b hb (by omega) (by omega)
    else
      if h_50009180 : b < 50009180 then
        if h_50009150 : b < 50009150 then
          if h_50009130 : b < 50009130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0913 b hb (by omega) (by omega)
          else
            if h_50009140 : b < 50009140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0915 b hb (by omega) (by omega)
        else
          if h_50009160 : b < 50009160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0916 b hb (by omega) (by omega)
          else
            if h_50009170 : b < 50009170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0918 b hb (by omega) (by omega)
      else
        if h_50009210 : b < 50009210 then
          if h_50009190 : b < 50009190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0919 b hb (by omega) (by omega)
          else
            if h_50009200 : b < 50009200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0921 b hb (by omega) (by omega)
        else
          if h_50009230 : b < 50009230 then
            if h_50009220 : b < 50009220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0923 b hb (by omega) (by omega)
          else
            if h_50009240 : b < 50009240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0925 b hb (by omega) (by omega)
  else
    if h_50009370 : b < 50009370 then
      if h_50009310 : b < 50009310 then
        if h_50009280 : b < 50009280 then
          if h_50009260 : b < 50009260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0926 b hb (by omega) (by omega)
          else
            if h_50009270 : b < 50009270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0928 b hb (by omega) (by omega)
        else
          if h_50009290 : b < 50009290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0929 b hb (by omega) (by omega)
          else
            if h_50009300 : b < 50009300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0931 b hb (by omega) (by omega)
      else
        if h_50009340 : b < 50009340 then
          if h_50009320 : b < 50009320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0932 b hb (by omega) (by omega)
          else
            if h_50009330 : b < 50009330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0934 b hb (by omega) (by omega)
        else
          if h_50009350 : b < 50009350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0935 b hb (by omega) (by omega)
          else
            if h_50009360 : b < 50009360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0937 b hb (by omega) (by omega)
    else
      if h_50009430 : b < 50009430 then
        if h_50009400 : b < 50009400 then
          if h_50009380 : b < 50009380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0938 b hb (by omega) (by omega)
          else
            if h_50009390 : b < 50009390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0940 b hb (by omega) (by omega)
        else
          if h_50009410 : b < 50009410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0941 b hb (by omega) (by omega)
          else
            if h_50009420 : b < 50009420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0943 b hb (by omega) (by omega)
      else
        if h_50009460 : b < 50009460 then
          if h_50009440 : b < 50009440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0944 b hb (by omega) (by omega)
          else
            if h_50009450 : b < 50009450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0946 b hb (by omega) (by omega)
        else
          if h_50009480 : b < 50009480 then
            if h_50009470 : b < 50009470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0948 b hb (by omega) (by omega)
          else
            if h_50009490 : b < 50009490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_c0950 b hb (by omega) (by omega)
