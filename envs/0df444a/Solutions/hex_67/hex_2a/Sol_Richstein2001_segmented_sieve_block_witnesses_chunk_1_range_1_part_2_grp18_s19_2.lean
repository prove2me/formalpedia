-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_s19
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:49:31.977747+00:00
-- url     : https://prove2.me/submissions/35ec4d15-58f4-4d7b-ac6d-8e70e8fa8d1d

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_c9.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0901
import Theorems.hex_47.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0902
import Theorems.hex_2e.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0903
import Theorems.hex_32.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0904
import Theorems.hex_9f.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0905
import Theorems.hex_d2.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0906
import Theorems.hex_e4.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0907
import Theorems.hex_4c.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0908
import Theorems.hex_fc.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0909
import Theorems.hex_bc.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0910
import Theorems.hex_f4.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0911
import Theorems.hex_e6.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0912
import Theorems.hex_76.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0913
import Theorems.hex_29.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0914
import Theorems.hex_37.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0915
import Theorems.hex_f3.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0916
import Theorems.hex_fb.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0917
import Theorems.hex_d7.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0918
import Theorems.hex_7a.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0919
import Theorems.hex_aa.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0920
import Theorems.hex_0a.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0921
import Theorems.hex_2d.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0922
import Theorems.hex_a0.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0923
import Theorems.hex_53.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0924
import Theorems.hex_fb.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0925
import Theorems.hex_b3.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0926
import Theorems.hex_f8.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0927
import Theorems.hex_f5.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0928
import Theorems.hex_32.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0929
import Theorems.hex_33.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0930
import Theorems.hex_63.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0931
import Theorems.hex_63.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0932
import Theorems.hex_1d.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0933
import Theorems.hex_b4.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0934
import Theorems.hex_e3.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0935
import Theorems.hex_9e.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0936
import Theorems.hex_5e.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0937
import Theorems.hex_f4.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0938
import Theorems.hex_e5.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0939
import Theorems.hex_b2.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0940
import Theorems.hex_70.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0941
import Theorems.hex_cd.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0942
import Theorems.hex_b7.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0943
import Theorems.hex_66.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0944
import Theorems.hex_ca.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0945
import Theorems.hex_cd.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0946
import Theorems.hex_28.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0947
import Theorems.hex_5e.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0948
import Theorems.hex_9c.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0949
import Theorems.hex_3c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0950

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51689000 <= b) (hhi : b < 51689500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51689250 : b < 51689250 then
    if h_51689120 : b < 51689120 then
      if h_51689060 : b < 51689060 then
        if h_51689030 : b < 51689030 then
          if h_51689010 : b < 51689010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0901 b hb (by omega) (by omega)
          else
            if h_51689020 : b < 51689020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0902 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0903 b hb (by omega) (by omega)
        else
          if h_51689040 : b < 51689040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0904 b hb (by omega) (by omega)
          else
            if h_51689050 : b < 51689050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0905 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0906 b hb (by omega) (by omega)
      else
        if h_51689090 : b < 51689090 then
          if h_51689070 : b < 51689070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0907 b hb (by omega) (by omega)
          else
            if h_51689080 : b < 51689080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0908 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0909 b hb (by omega) (by omega)
        else
          if h_51689100 : b < 51689100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0910 b hb (by omega) (by omega)
          else
            if h_51689110 : b < 51689110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0911 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0912 b hb (by omega) (by omega)
    else
      if h_51689180 : b < 51689180 then
        if h_51689150 : b < 51689150 then
          if h_51689130 : b < 51689130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0913 b hb (by omega) (by omega)
          else
            if h_51689140 : b < 51689140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0914 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0915 b hb (by omega) (by omega)
        else
          if h_51689160 : b < 51689160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0916 b hb (by omega) (by omega)
          else
            if h_51689170 : b < 51689170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0917 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0918 b hb (by omega) (by omega)
      else
        if h_51689210 : b < 51689210 then
          if h_51689190 : b < 51689190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0919 b hb (by omega) (by omega)
          else
            if h_51689200 : b < 51689200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0920 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0921 b hb (by omega) (by omega)
        else
          if h_51689230 : b < 51689230 then
            if h_51689220 : b < 51689220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0922 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0923 b hb (by omega) (by omega)
          else
            if h_51689240 : b < 51689240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0924 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0925 b hb (by omega) (by omega)
  else
    if h_51689370 : b < 51689370 then
      if h_51689310 : b < 51689310 then
        if h_51689280 : b < 51689280 then
          if h_51689260 : b < 51689260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0926 b hb (by omega) (by omega)
          else
            if h_51689270 : b < 51689270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0927 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0928 b hb (by omega) (by omega)
        else
          if h_51689290 : b < 51689290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0929 b hb (by omega) (by omega)
          else
            if h_51689300 : b < 51689300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0930 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0931 b hb (by omega) (by omega)
      else
        if h_51689340 : b < 51689340 then
          if h_51689320 : b < 51689320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0932 b hb (by omega) (by omega)
          else
            if h_51689330 : b < 51689330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0933 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0934 b hb (by omega) (by omega)
        else
          if h_51689350 : b < 51689350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0935 b hb (by omega) (by omega)
          else
            if h_51689360 : b < 51689360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0936 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0937 b hb (by omega) (by omega)
    else
      if h_51689430 : b < 51689430 then
        if h_51689400 : b < 51689400 then
          if h_51689380 : b < 51689380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0938 b hb (by omega) (by omega)
          else
            if h_51689390 : b < 51689390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0939 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0940 b hb (by omega) (by omega)
        else
          if h_51689410 : b < 51689410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0941 b hb (by omega) (by omega)
          else
            if h_51689420 : b < 51689420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0942 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0943 b hb (by omega) (by omega)
      else
        if h_51689460 : b < 51689460 then
          if h_51689440 : b < 51689440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0944 b hb (by omega) (by omega)
          else
            if h_51689450 : b < 51689450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0945 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0946 b hb (by omega) (by omega)
        else
          if h_51689480 : b < 51689480 then
            if h_51689470 : b < 51689470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0947 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0948 b hb (by omega) (by omega)
          else
            if h_51689490 : b < 51689490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0949 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp18_k0950 b hb (by omega) (by omega)
