-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_s01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:06:42.018321+00:00
-- url     : https://prove2.me/submissions/5b4f8b47-29ec-4fb0-963e-8c99c6bf4153

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_4e.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0001
import Theorems.hex_9e.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0002
import Theorems.hex_70.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0003
import Theorems.hex_64.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0004
import Theorems.hex_ef.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0005
import Theorems.hex_65.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0006
import Theorems.hex_f1.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0007
import Theorems.hex_12.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0008
import Theorems.hex_2b.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0009
import Theorems.hex_68.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0010
import Theorems.hex_a0.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0011
import Theorems.hex_6f.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0012
import Theorems.hex_c8.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0013
import Theorems.hex_4c.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0014
import Theorems.hex_0d.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0015
import Theorems.hex_66.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0016
import Theorems.hex_0b.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0017
import Theorems.hex_9e.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0018
import Theorems.hex_cc.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0019
import Theorems.hex_86.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0020
import Theorems.hex_04.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0021
import Theorems.hex_61.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0022
import Theorems.hex_3a.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0023
import Theorems.hex_16.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0024
import Theorems.hex_8c.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0025
import Theorems.hex_a3.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0026
import Theorems.hex_b1.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0027
import Theorems.hex_90.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0028
import Theorems.hex_5f.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0029
import Theorems.hex_c1.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0030
import Theorems.hex_be.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0031
import Theorems.hex_ad.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0032
import Theorems.hex_76.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0033
import Theorems.hex_2e.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0034
import Theorems.hex_9c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0035
import Theorems.hex_1d.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0036
import Theorems.hex_2a.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0037
import Theorems.hex_ce.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0038
import Theorems.hex_91.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0039
import Theorems.hex_3d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0040
import Theorems.hex_35.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0041
import Theorems.hex_f8.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0042
import Theorems.hex_cf.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0043
import Theorems.hex_66.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0044
import Theorems.hex_97.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0045
import Theorems.hex_78.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0046
import Theorems.hex_c7.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0047
import Theorems.hex_13.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0048
import Theorems.hex_b5.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0049
import Theorems.hex_7a.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51920000 <= b) (hhi : b < 51920500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51920250 : b < 51920250 then
    if h_51920120 : b < 51920120 then
      if h_51920060 : b < 51920060 then
        if h_51920030 : b < 51920030 then
          if h_51920010 : b < 51920010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0001 b hb (by omega) (by omega)
          else
            if h_51920020 : b < 51920020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0003 b hb (by omega) (by omega)
        else
          if h_51920040 : b < 51920040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0004 b hb (by omega) (by omega)
          else
            if h_51920050 : b < 51920050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0006 b hb (by omega) (by omega)
      else
        if h_51920090 : b < 51920090 then
          if h_51920070 : b < 51920070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0007 b hb (by omega) (by omega)
          else
            if h_51920080 : b < 51920080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0009 b hb (by omega) (by omega)
        else
          if h_51920100 : b < 51920100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0010 b hb (by omega) (by omega)
          else
            if h_51920110 : b < 51920110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0012 b hb (by omega) (by omega)
    else
      if h_51920180 : b < 51920180 then
        if h_51920150 : b < 51920150 then
          if h_51920130 : b < 51920130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0013 b hb (by omega) (by omega)
          else
            if h_51920140 : b < 51920140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0015 b hb (by omega) (by omega)
        else
          if h_51920160 : b < 51920160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0016 b hb (by omega) (by omega)
          else
            if h_51920170 : b < 51920170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0018 b hb (by omega) (by omega)
      else
        if h_51920210 : b < 51920210 then
          if h_51920190 : b < 51920190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0019 b hb (by omega) (by omega)
          else
            if h_51920200 : b < 51920200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0021 b hb (by omega) (by omega)
        else
          if h_51920230 : b < 51920230 then
            if h_51920220 : b < 51920220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0023 b hb (by omega) (by omega)
          else
            if h_51920240 : b < 51920240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0025 b hb (by omega) (by omega)
  else
    if h_51920370 : b < 51920370 then
      if h_51920310 : b < 51920310 then
        if h_51920280 : b < 51920280 then
          if h_51920260 : b < 51920260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0026 b hb (by omega) (by omega)
          else
            if h_51920270 : b < 51920270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0028 b hb (by omega) (by omega)
        else
          if h_51920290 : b < 51920290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0029 b hb (by omega) (by omega)
          else
            if h_51920300 : b < 51920300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0031 b hb (by omega) (by omega)
      else
        if h_51920340 : b < 51920340 then
          if h_51920320 : b < 51920320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0032 b hb (by omega) (by omega)
          else
            if h_51920330 : b < 51920330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0034 b hb (by omega) (by omega)
        else
          if h_51920350 : b < 51920350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0035 b hb (by omega) (by omega)
          else
            if h_51920360 : b < 51920360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0037 b hb (by omega) (by omega)
    else
      if h_51920430 : b < 51920430 then
        if h_51920400 : b < 51920400 then
          if h_51920380 : b < 51920380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0038 b hb (by omega) (by omega)
          else
            if h_51920390 : b < 51920390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0040 b hb (by omega) (by omega)
        else
          if h_51920410 : b < 51920410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0041 b hb (by omega) (by omega)
          else
            if h_51920420 : b < 51920420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0043 b hb (by omega) (by omega)
      else
        if h_51920460 : b < 51920460 then
          if h_51920440 : b < 51920440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0044 b hb (by omega) (by omega)
          else
            if h_51920450 : b < 51920450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0046 b hb (by omega) (by omega)
        else
          if h_51920480 : b < 51920480 then
            if h_51920470 : b < 51920470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0048 b hb (by omega) (by omega)
          else
            if h_51920490 : b < 51920490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp24_k0050 b hb (by omega) (by omega)
