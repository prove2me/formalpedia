-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_s63
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:17:52.262725+00:00
-- url     : https://prove2.me/submissions/c6e75403-9eb1-4d7a-86e7-0db42909ceac

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d7.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3101
import Theorems.hex_82.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3102
import Theorems.hex_63.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3103
import Theorems.hex_04.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3104
import Theorems.hex_57.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3105
import Theorems.hex_56.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3106
import Theorems.hex_eb.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3107
import Theorems.hex_2f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3108
import Theorems.hex_ab.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3109
import Theorems.hex_5f.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3110
import Theorems.hex_0a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3111
import Theorems.hex_7f.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3112
import Theorems.hex_7f.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3113
import Theorems.hex_01.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3114
import Theorems.hex_dc.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3115
import Theorems.hex_27.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3116
import Theorems.hex_1e.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3117
import Theorems.hex_33.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3118
import Theorems.hex_71.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3119
import Theorems.hex_95.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3120
import Theorems.hex_9a.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3121
import Theorems.hex_fc.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3122
import Theorems.hex_be.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3123
import Theorems.hex_91.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3124
import Theorems.hex_a2.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3125
import Theorems.hex_5b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3126
import Theorems.hex_c6.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3127
import Theorems.hex_78.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3128
import Theorems.hex_8c.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3129
import Theorems.hex_bd.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3130
import Theorems.hex_4e.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3131
import Theorems.hex_37.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3132
import Theorems.hex_f0.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3133
import Theorems.hex_f8.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3134
import Theorems.hex_ed.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3135
import Theorems.hex_97.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3136
import Theorems.hex_1e.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3137
import Theorems.hex_5b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3138
import Theorems.hex_42.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3139
import Theorems.hex_93.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3140
import Theorems.hex_3c.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3141
import Theorems.hex_8c.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3142
import Theorems.hex_c9.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3143
import Theorems.hex_01.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3144
import Theorems.hex_20.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3145
import Theorems.hex_17.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3146
import Theorems.hex_9a.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3147
import Theorems.hex_41.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3148
import Theorems.hex_a5.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3149
import Theorems.hex_ef.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51391000 <= b) (hhi : b < 51391500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51391250 : b < 51391250 then
    if h_51391120 : b < 51391120 then
      if h_51391060 : b < 51391060 then
        if h_51391030 : b < 51391030 then
          if h_51391010 : b < 51391010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3101 b hb (by omega) (by omega)
          else
            if h_51391020 : b < 51391020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3103 b hb (by omega) (by omega)
        else
          if h_51391040 : b < 51391040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3104 b hb (by omega) (by omega)
          else
            if h_51391050 : b < 51391050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3106 b hb (by omega) (by omega)
      else
        if h_51391090 : b < 51391090 then
          if h_51391070 : b < 51391070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3107 b hb (by omega) (by omega)
          else
            if h_51391080 : b < 51391080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3109 b hb (by omega) (by omega)
        else
          if h_51391100 : b < 51391100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3110 b hb (by omega) (by omega)
          else
            if h_51391110 : b < 51391110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3112 b hb (by omega) (by omega)
    else
      if h_51391180 : b < 51391180 then
        if h_51391150 : b < 51391150 then
          if h_51391130 : b < 51391130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3113 b hb (by omega) (by omega)
          else
            if h_51391140 : b < 51391140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3115 b hb (by omega) (by omega)
        else
          if h_51391160 : b < 51391160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3116 b hb (by omega) (by omega)
          else
            if h_51391170 : b < 51391170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3118 b hb (by omega) (by omega)
      else
        if h_51391210 : b < 51391210 then
          if h_51391190 : b < 51391190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3119 b hb (by omega) (by omega)
          else
            if h_51391200 : b < 51391200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3121 b hb (by omega) (by omega)
        else
          if h_51391230 : b < 51391230 then
            if h_51391220 : b < 51391220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3123 b hb (by omega) (by omega)
          else
            if h_51391240 : b < 51391240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3125 b hb (by omega) (by omega)
  else
    if h_51391370 : b < 51391370 then
      if h_51391310 : b < 51391310 then
        if h_51391280 : b < 51391280 then
          if h_51391260 : b < 51391260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3126 b hb (by omega) (by omega)
          else
            if h_51391270 : b < 51391270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3128 b hb (by omega) (by omega)
        else
          if h_51391290 : b < 51391290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3129 b hb (by omega) (by omega)
          else
            if h_51391300 : b < 51391300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3131 b hb (by omega) (by omega)
      else
        if h_51391340 : b < 51391340 then
          if h_51391320 : b < 51391320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3132 b hb (by omega) (by omega)
          else
            if h_51391330 : b < 51391330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3134 b hb (by omega) (by omega)
        else
          if h_51391350 : b < 51391350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3135 b hb (by omega) (by omega)
          else
            if h_51391360 : b < 51391360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3137 b hb (by omega) (by omega)
    else
      if h_51391430 : b < 51391430 then
        if h_51391400 : b < 51391400 then
          if h_51391380 : b < 51391380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3138 b hb (by omega) (by omega)
          else
            if h_51391390 : b < 51391390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3140 b hb (by omega) (by omega)
        else
          if h_51391410 : b < 51391410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3141 b hb (by omega) (by omega)
          else
            if h_51391420 : b < 51391420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3143 b hb (by omega) (by omega)
      else
        if h_51391460 : b < 51391460 then
          if h_51391440 : b < 51391440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3144 b hb (by omega) (by omega)
          else
            if h_51391450 : b < 51391450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3146 b hb (by omega) (by omega)
        else
          if h_51391480 : b < 51391480 then
            if h_51391470 : b < 51391470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3148 b hb (by omega) (by omega)
          else
            if h_51391490 : b < 51391490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp10_k3150 b hb (by omega) (by omega)
