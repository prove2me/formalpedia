-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:37:05.513997+00:00
-- url     : https://prove2.me/submissions/4490fa63-e3f3-4643-b4e9-e66b29ce5002

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_ed.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0901
import Theorems.hex_a6.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0902
import Theorems.hex_c9.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0903
import Theorems.hex_93.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0904
import Theorems.hex_2e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0905
import Theorems.hex_2c.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0906
import Theorems.hex_98.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0907
import Theorems.hex_f6.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0908
import Theorems.hex_30.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0909
import Theorems.hex_2c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0910
import Theorems.hex_35.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0911
import Theorems.hex_1b.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0912
import Theorems.hex_f6.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0913
import Theorems.hex_80.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0914
import Theorems.hex_c0.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0915
import Theorems.hex_75.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0916
import Theorems.hex_02.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0917
import Theorems.hex_f5.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0918
import Theorems.hex_96.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0919
import Theorems.hex_7a.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0920
import Theorems.hex_62.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0921
import Theorems.hex_9f.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0922
import Theorems.hex_eb.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0923
import Theorems.hex_ec.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0924
import Theorems.hex_e4.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0925
import Theorems.hex_e4.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0926
import Theorems.hex_19.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0927
import Theorems.hex_e1.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0928
import Theorems.hex_96.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0929
import Theorems.hex_42.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0930
import Theorems.hex_ae.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0931
import Theorems.hex_e1.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0932
import Theorems.hex_00.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0933
import Theorems.hex_1e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0934
import Theorems.hex_b1.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0935
import Theorems.hex_8a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0936
import Theorems.hex_60.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0937
import Theorems.hex_b7.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0938
import Theorems.hex_6c.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0939
import Theorems.hex_da.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0940
import Theorems.hex_3e.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0941
import Theorems.hex_b3.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0942
import Theorems.hex_d6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0943
import Theorems.hex_12.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0944
import Theorems.hex_4e.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0945
import Theorems.hex_35.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0946
import Theorems.hex_f3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0947
import Theorems.hex_d5.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0948
import Theorems.hex_8d.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0949
import Theorems.hex_c5.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51609000 <= b) (hhi : b < 51609500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51609250 : b < 51609250 then
    if h_51609120 : b < 51609120 then
      if h_51609060 : b < 51609060 then
        if h_51609030 : b < 51609030 then
          if h_51609010 : b < 51609010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0901 b hb (by omega) (by omega)
          else
            if h_51609020 : b < 51609020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0903 b hb (by omega) (by omega)
        else
          if h_51609040 : b < 51609040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0904 b hb (by omega) (by omega)
          else
            if h_51609050 : b < 51609050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0906 b hb (by omega) (by omega)
      else
        if h_51609090 : b < 51609090 then
          if h_51609070 : b < 51609070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0907 b hb (by omega) (by omega)
          else
            if h_51609080 : b < 51609080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0909 b hb (by omega) (by omega)
        else
          if h_51609100 : b < 51609100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0910 b hb (by omega) (by omega)
          else
            if h_51609110 : b < 51609110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0912 b hb (by omega) (by omega)
    else
      if h_51609180 : b < 51609180 then
        if h_51609150 : b < 51609150 then
          if h_51609130 : b < 51609130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0913 b hb (by omega) (by omega)
          else
            if h_51609140 : b < 51609140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0915 b hb (by omega) (by omega)
        else
          if h_51609160 : b < 51609160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0916 b hb (by omega) (by omega)
          else
            if h_51609170 : b < 51609170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0918 b hb (by omega) (by omega)
      else
        if h_51609210 : b < 51609210 then
          if h_51609190 : b < 51609190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0919 b hb (by omega) (by omega)
          else
            if h_51609200 : b < 51609200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0921 b hb (by omega) (by omega)
        else
          if h_51609230 : b < 51609230 then
            if h_51609220 : b < 51609220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0923 b hb (by omega) (by omega)
          else
            if h_51609240 : b < 51609240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0925 b hb (by omega) (by omega)
  else
    if h_51609370 : b < 51609370 then
      if h_51609310 : b < 51609310 then
        if h_51609280 : b < 51609280 then
          if h_51609260 : b < 51609260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0926 b hb (by omega) (by omega)
          else
            if h_51609270 : b < 51609270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0928 b hb (by omega) (by omega)
        else
          if h_51609290 : b < 51609290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0929 b hb (by omega) (by omega)
          else
            if h_51609300 : b < 51609300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0931 b hb (by omega) (by omega)
      else
        if h_51609340 : b < 51609340 then
          if h_51609320 : b < 51609320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0932 b hb (by omega) (by omega)
          else
            if h_51609330 : b < 51609330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0934 b hb (by omega) (by omega)
        else
          if h_51609350 : b < 51609350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0935 b hb (by omega) (by omega)
          else
            if h_51609360 : b < 51609360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0937 b hb (by omega) (by omega)
    else
      if h_51609430 : b < 51609430 then
        if h_51609400 : b < 51609400 then
          if h_51609380 : b < 51609380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0938 b hb (by omega) (by omega)
          else
            if h_51609390 : b < 51609390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0940 b hb (by omega) (by omega)
        else
          if h_51609410 : b < 51609410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0941 b hb (by omega) (by omega)
          else
            if h_51609420 : b < 51609420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0943 b hb (by omega) (by omega)
      else
        if h_51609460 : b < 51609460 then
          if h_51609440 : b < 51609440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0944 b hb (by omega) (by omega)
          else
            if h_51609450 : b < 51609450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0946 b hb (by omega) (by omega)
        else
          if h_51609480 : b < 51609480 then
            if h_51609470 : b < 51609470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0948 b hb (by omega) (by omega)
          else
            if h_51609490 : b < 51609490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0950 b hb (by omega) (by omega)
