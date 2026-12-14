-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_s81
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:09:14.2209+00:00
-- url     : https://prove2.me/submissions/f76d2815-4ab4-46cb-b0ed-8d0a94d7b878

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_11.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4001
import Theorems.hex_34.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4002
import Theorems.hex_f8.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4003
import Theorems.hex_32.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4004
import Theorems.hex_e0.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4005
import Theorems.hex_72.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4006
import Theorems.hex_8e.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4007
import Theorems.hex_f6.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4008
import Theorems.hex_67.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4009
import Theorems.hex_e7.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4010
import Theorems.hex_0c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4011
import Theorems.hex_f6.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4012
import Theorems.hex_4e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4013
import Theorems.hex_7c.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4014
import Theorems.hex_b5.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4015
import Theorems.hex_e7.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4016
import Theorems.hex_ac.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4017
import Theorems.hex_97.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4018
import Theorems.hex_32.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4019
import Theorems.hex_3a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4020
import Theorems.hex_6a.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4021
import Theorems.hex_63.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4022
import Theorems.hex_6a.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4023
import Theorems.hex_4b.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4024
import Theorems.hex_ab.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4025
import Theorems.hex_28.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4026
import Theorems.hex_a7.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4027
import Theorems.hex_9d.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4028
import Theorems.hex_b2.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4029
import Theorems.hex_33.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4030
import Theorems.hex_7b.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4031
import Theorems.hex_02.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4032
import Theorems.hex_7d.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4033
import Theorems.hex_4f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4034
import Theorems.hex_ca.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4035
import Theorems.hex_43.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4036
import Theorems.hex_16.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4037
import Theorems.hex_0b.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4038
import Theorems.hex_a3.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4039
import Theorems.hex_aa.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4040
import Theorems.hex_04.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4041
import Theorems.hex_da.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4042
import Theorems.hex_86.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4043
import Theorems.hex_17.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4044
import Theorems.hex_6e.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4045
import Theorems.hex_91.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4046
import Theorems.hex_3e.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4047
import Theorems.hex_d3.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4048
import Theorems.hex_5d.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4049
import Theorems.hex_7d.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50347000 <= b) (hhi : b < 50347500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50347250 : b < 50347250 then
    if h_50347120 : b < 50347120 then
      if h_50347060 : b < 50347060 then
        if h_50347030 : b < 50347030 then
          if h_50347010 : b < 50347010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4001 b hb (by omega) (by omega)
          else
            if h_50347020 : b < 50347020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4003 b hb (by omega) (by omega)
        else
          if h_50347040 : b < 50347040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4004 b hb (by omega) (by omega)
          else
            if h_50347050 : b < 50347050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4006 b hb (by omega) (by omega)
      else
        if h_50347090 : b < 50347090 then
          if h_50347070 : b < 50347070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4007 b hb (by omega) (by omega)
          else
            if h_50347080 : b < 50347080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4009 b hb (by omega) (by omega)
        else
          if h_50347100 : b < 50347100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4010 b hb (by omega) (by omega)
          else
            if h_50347110 : b < 50347110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4012 b hb (by omega) (by omega)
    else
      if h_50347180 : b < 50347180 then
        if h_50347150 : b < 50347150 then
          if h_50347130 : b < 50347130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4013 b hb (by omega) (by omega)
          else
            if h_50347140 : b < 50347140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4015 b hb (by omega) (by omega)
        else
          if h_50347160 : b < 50347160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4016 b hb (by omega) (by omega)
          else
            if h_50347170 : b < 50347170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4018 b hb (by omega) (by omega)
      else
        if h_50347210 : b < 50347210 then
          if h_50347190 : b < 50347190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4019 b hb (by omega) (by omega)
          else
            if h_50347200 : b < 50347200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4021 b hb (by omega) (by omega)
        else
          if h_50347230 : b < 50347230 then
            if h_50347220 : b < 50347220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4023 b hb (by omega) (by omega)
          else
            if h_50347240 : b < 50347240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4025 b hb (by omega) (by omega)
  else
    if h_50347370 : b < 50347370 then
      if h_50347310 : b < 50347310 then
        if h_50347280 : b < 50347280 then
          if h_50347260 : b < 50347260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4026 b hb (by omega) (by omega)
          else
            if h_50347270 : b < 50347270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4028 b hb (by omega) (by omega)
        else
          if h_50347290 : b < 50347290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4029 b hb (by omega) (by omega)
          else
            if h_50347300 : b < 50347300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4031 b hb (by omega) (by omega)
      else
        if h_50347340 : b < 50347340 then
          if h_50347320 : b < 50347320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4032 b hb (by omega) (by omega)
          else
            if h_50347330 : b < 50347330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4034 b hb (by omega) (by omega)
        else
          if h_50347350 : b < 50347350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4035 b hb (by omega) (by omega)
          else
            if h_50347360 : b < 50347360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4037 b hb (by omega) (by omega)
    else
      if h_50347430 : b < 50347430 then
        if h_50347400 : b < 50347400 then
          if h_50347380 : b < 50347380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4038 b hb (by omega) (by omega)
          else
            if h_50347390 : b < 50347390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4040 b hb (by omega) (by omega)
        else
          if h_50347410 : b < 50347410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4041 b hb (by omega) (by omega)
          else
            if h_50347420 : b < 50347420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4043 b hb (by omega) (by omega)
      else
        if h_50347460 : b < 50347460 then
          if h_50347440 : b < 50347440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4044 b hb (by omega) (by omega)
          else
            if h_50347450 : b < 50347450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4046 b hb (by omega) (by omega)
        else
          if h_50347480 : b < 50347480 then
            if h_50347470 : b < 50347470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4048 b hb (by omega) (by omega)
          else
            if h_50347490 : b < 50347490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp07_k4050 b hb (by omega) (by omega)
