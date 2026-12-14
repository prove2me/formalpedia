-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_s20
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:23:41.726779+00:00
-- url     : https://prove2.me/submissions/70d7dfaf-6493-402f-99ef-ddac644e54a3

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_46.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0951
import Theorems.hex_a0.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0952
import Theorems.hex_d0.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0953
import Theorems.hex_6f.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0954
import Theorems.hex_0f.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0955
import Theorems.hex_3a.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0956
import Theorems.hex_99.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0957
import Theorems.hex_78.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0958
import Theorems.hex_be.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0959
import Theorems.hex_b8.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0960
import Theorems.hex_c6.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0961
import Theorems.hex_57.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0962
import Theorems.hex_ca.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0963
import Theorems.hex_d4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0964
import Theorems.hex_ab.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0965
import Theorems.hex_7e.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0966
import Theorems.hex_51.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0967
import Theorems.hex_bc.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0968
import Theorems.hex_d0.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0969
import Theorems.hex_38.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0970
import Theorems.hex_38.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0971
import Theorems.hex_b7.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0972
import Theorems.hex_6f.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0973
import Theorems.hex_d2.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0974
import Theorems.hex_3c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0975
import Theorems.hex_e3.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0976
import Theorems.hex_a7.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0977
import Theorems.hex_a7.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0978
import Theorems.hex_df.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0979
import Theorems.hex_78.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0980
import Theorems.hex_5d.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0981
import Theorems.hex_3c.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0982
import Theorems.hex_9b.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0983
import Theorems.hex_f5.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0984
import Theorems.hex_fc.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0985
import Theorems.hex_11.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0986
import Theorems.hex_a6.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0987
import Theorems.hex_40.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0988
import Theorems.hex_9b.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0989
import Theorems.hex_b5.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0990
import Theorems.hex_1e.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0991
import Theorems.hex_03.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0992
import Theorems.hex_98.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0993
import Theorems.hex_34.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0994
import Theorems.hex_c2.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0995
import Theorems.hex_eb.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0996
import Theorems.hex_16.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0997
import Theorems.hex_9f.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0998
import Theorems.hex_38.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0999
import Theorems.hex_2d.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1000

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51449500 <= b) (hhi : b < 51450000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51449750 : b < 51449750 then
    if h_51449620 : b < 51449620 then
      if h_51449560 : b < 51449560 then
        if h_51449530 : b < 51449530 then
          if h_51449510 : b < 51449510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0951 b hb (by omega) (by omega)
          else
            if h_51449520 : b < 51449520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0952 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0953 b hb (by omega) (by omega)
        else
          if h_51449540 : b < 51449540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0954 b hb (by omega) (by omega)
          else
            if h_51449550 : b < 51449550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0955 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0956 b hb (by omega) (by omega)
      else
        if h_51449590 : b < 51449590 then
          if h_51449570 : b < 51449570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0957 b hb (by omega) (by omega)
          else
            if h_51449580 : b < 51449580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0958 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0959 b hb (by omega) (by omega)
        else
          if h_51449600 : b < 51449600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0960 b hb (by omega) (by omega)
          else
            if h_51449610 : b < 51449610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0961 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0962 b hb (by omega) (by omega)
    else
      if h_51449680 : b < 51449680 then
        if h_51449650 : b < 51449650 then
          if h_51449630 : b < 51449630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0963 b hb (by omega) (by omega)
          else
            if h_51449640 : b < 51449640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0964 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0965 b hb (by omega) (by omega)
        else
          if h_51449660 : b < 51449660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0966 b hb (by omega) (by omega)
          else
            if h_51449670 : b < 51449670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0967 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0968 b hb (by omega) (by omega)
      else
        if h_51449710 : b < 51449710 then
          if h_51449690 : b < 51449690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0969 b hb (by omega) (by omega)
          else
            if h_51449700 : b < 51449700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0970 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0971 b hb (by omega) (by omega)
        else
          if h_51449730 : b < 51449730 then
            if h_51449720 : b < 51449720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0972 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0973 b hb (by omega) (by omega)
          else
            if h_51449740 : b < 51449740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0974 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0975 b hb (by omega) (by omega)
  else
    if h_51449870 : b < 51449870 then
      if h_51449810 : b < 51449810 then
        if h_51449780 : b < 51449780 then
          if h_51449760 : b < 51449760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0976 b hb (by omega) (by omega)
          else
            if h_51449770 : b < 51449770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0977 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0978 b hb (by omega) (by omega)
        else
          if h_51449790 : b < 51449790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0979 b hb (by omega) (by omega)
          else
            if h_51449800 : b < 51449800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0980 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0981 b hb (by omega) (by omega)
      else
        if h_51449840 : b < 51449840 then
          if h_51449820 : b < 51449820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0982 b hb (by omega) (by omega)
          else
            if h_51449830 : b < 51449830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0983 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0984 b hb (by omega) (by omega)
        else
          if h_51449850 : b < 51449850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0985 b hb (by omega) (by omega)
          else
            if h_51449860 : b < 51449860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0986 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0987 b hb (by omega) (by omega)
    else
      if h_51449930 : b < 51449930 then
        if h_51449900 : b < 51449900 then
          if h_51449880 : b < 51449880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0988 b hb (by omega) (by omega)
          else
            if h_51449890 : b < 51449890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0989 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0990 b hb (by omega) (by omega)
        else
          if h_51449910 : b < 51449910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0991 b hb (by omega) (by omega)
          else
            if h_51449920 : b < 51449920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0992 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0993 b hb (by omega) (by omega)
      else
        if h_51449960 : b < 51449960 then
          if h_51449940 : b < 51449940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0994 b hb (by omega) (by omega)
          else
            if h_51449950 : b < 51449950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0995 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0996 b hb (by omega) (by omega)
        else
          if h_51449980 : b < 51449980 then
            if h_51449970 : b < 51449970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0997 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0998 b hb (by omega) (by omega)
          else
            if h_51449990 : b < 51449990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k0999 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp12_k1000 b hb (by omega) (by omega)
