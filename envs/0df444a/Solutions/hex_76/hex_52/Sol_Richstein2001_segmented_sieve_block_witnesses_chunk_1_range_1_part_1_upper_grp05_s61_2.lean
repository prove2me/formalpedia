-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_s61
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:03:43.069543+00:00
-- url     : https://prove2.me/submissions/60ad5e3e-5ded-4190-97fd-775b5eb2d43f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_48.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3001
import Theorems.hex_d1.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3002
import Theorems.hex_b9.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3003
import Theorems.hex_bd.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3004
import Theorems.hex_7c.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3005
import Theorems.hex_df.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3006
import Theorems.hex_ea.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3007
import Theorems.hex_5b.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3008
import Theorems.hex_3d.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3009
import Theorems.hex_87.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3010
import Theorems.hex_bd.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3011
import Theorems.hex_b2.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3012
import Theorems.hex_39.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3013
import Theorems.hex_e5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3014
import Theorems.hex_02.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3015
import Theorems.hex_68.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3016
import Theorems.hex_31.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3017
import Theorems.hex_56.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3018
import Theorems.hex_57.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3019
import Theorems.hex_e5.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3020
import Theorems.hex_a7.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3021
import Theorems.hex_27.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3022
import Theorems.hex_18.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3023
import Theorems.hex_42.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3024
import Theorems.hex_4e.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3025
import Theorems.hex_c1.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3026
import Theorems.hex_8f.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3027
import Theorems.hex_84.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3028
import Theorems.hex_95.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3029
import Theorems.hex_9b.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3030
import Theorems.hex_91.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3031
import Theorems.hex_44.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3032
import Theorems.hex_96.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3033
import Theorems.hex_a0.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3034
import Theorems.hex_01.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3035
import Theorems.hex_b5.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3036
import Theorems.hex_1c.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3037
import Theorems.hex_fb.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3038
import Theorems.hex_47.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3039
import Theorems.hex_e0.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3040
import Theorems.hex_a3.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3041
import Theorems.hex_4c.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3042
import Theorems.hex_7e.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3043
import Theorems.hex_de.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3044
import Theorems.hex_41.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3045
import Theorems.hex_e8.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3046
import Theorems.hex_28.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3047
import Theorems.hex_82.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3048
import Theorems.hex_31.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3049
import Theorems.hex_f9.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3050

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50238000 <= b) (hhi : b < 50238500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50238250 : b < 50238250 then
    if h_50238120 : b < 50238120 then
      if h_50238060 : b < 50238060 then
        if h_50238030 : b < 50238030 then
          if h_50238010 : b < 50238010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3001 b hb (by omega) (by omega)
          else
            if h_50238020 : b < 50238020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3002 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3003 b hb (by omega) (by omega)
        else
          if h_50238040 : b < 50238040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3004 b hb (by omega) (by omega)
          else
            if h_50238050 : b < 50238050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3005 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3006 b hb (by omega) (by omega)
      else
        if h_50238090 : b < 50238090 then
          if h_50238070 : b < 50238070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3007 b hb (by omega) (by omega)
          else
            if h_50238080 : b < 50238080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3008 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3009 b hb (by omega) (by omega)
        else
          if h_50238100 : b < 50238100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3010 b hb (by omega) (by omega)
          else
            if h_50238110 : b < 50238110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3011 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3012 b hb (by omega) (by omega)
    else
      if h_50238180 : b < 50238180 then
        if h_50238150 : b < 50238150 then
          if h_50238130 : b < 50238130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3013 b hb (by omega) (by omega)
          else
            if h_50238140 : b < 50238140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3014 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3015 b hb (by omega) (by omega)
        else
          if h_50238160 : b < 50238160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3016 b hb (by omega) (by omega)
          else
            if h_50238170 : b < 50238170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3017 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3018 b hb (by omega) (by omega)
      else
        if h_50238210 : b < 50238210 then
          if h_50238190 : b < 50238190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3019 b hb (by omega) (by omega)
          else
            if h_50238200 : b < 50238200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3020 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3021 b hb (by omega) (by omega)
        else
          if h_50238230 : b < 50238230 then
            if h_50238220 : b < 50238220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3022 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3023 b hb (by omega) (by omega)
          else
            if h_50238240 : b < 50238240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3024 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3025 b hb (by omega) (by omega)
  else
    if h_50238370 : b < 50238370 then
      if h_50238310 : b < 50238310 then
        if h_50238280 : b < 50238280 then
          if h_50238260 : b < 50238260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3026 b hb (by omega) (by omega)
          else
            if h_50238270 : b < 50238270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3027 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3028 b hb (by omega) (by omega)
        else
          if h_50238290 : b < 50238290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3029 b hb (by omega) (by omega)
          else
            if h_50238300 : b < 50238300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3030 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3031 b hb (by omega) (by omega)
      else
        if h_50238340 : b < 50238340 then
          if h_50238320 : b < 50238320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3032 b hb (by omega) (by omega)
          else
            if h_50238330 : b < 50238330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3033 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3034 b hb (by omega) (by omega)
        else
          if h_50238350 : b < 50238350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3035 b hb (by omega) (by omega)
          else
            if h_50238360 : b < 50238360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3036 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3037 b hb (by omega) (by omega)
    else
      if h_50238430 : b < 50238430 then
        if h_50238400 : b < 50238400 then
          if h_50238380 : b < 50238380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3038 b hb (by omega) (by omega)
          else
            if h_50238390 : b < 50238390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3039 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3040 b hb (by omega) (by omega)
        else
          if h_50238410 : b < 50238410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3041 b hb (by omega) (by omega)
          else
            if h_50238420 : b < 50238420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3042 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3043 b hb (by omega) (by omega)
      else
        if h_50238460 : b < 50238460 then
          if h_50238440 : b < 50238440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3044 b hb (by omega) (by omega)
          else
            if h_50238450 : b < 50238450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3045 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3046 b hb (by omega) (by omega)
        else
          if h_50238480 : b < 50238480 then
            if h_50238470 : b < 50238470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3047 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3048 b hb (by omega) (by omega)
          else
            if h_50238490 : b < 50238490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3049 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp05_k3050 b hb (by omega) (by omega)
