-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_s63
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:26:38.781396+00:00
-- url     : https://prove2.me/submissions/3bbbc23e-f499-4438-b4cf-cb01b7b656a0

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_77.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3101
import Theorems.hex_86.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3102
import Theorems.hex_d3.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3103
import Theorems.hex_24.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3104
import Theorems.hex_df.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3105
import Theorems.hex_2e.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3106
import Theorems.hex_a2.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3107
import Theorems.hex_f7.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3108
import Theorems.hex_25.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3109
import Theorems.hex_92.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3110
import Theorems.hex_ab.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3111
import Theorems.hex_33.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3112
import Theorems.hex_01.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3113
import Theorems.hex_8a.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3114
import Theorems.hex_a3.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3115
import Theorems.hex_79.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3116
import Theorems.hex_86.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3117
import Theorems.hex_40.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3118
import Theorems.hex_82.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3119
import Theorems.hex_55.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3120
import Theorems.hex_41.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3121
import Theorems.hex_52.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3122
import Theorems.hex_15.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3123
import Theorems.hex_ff.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3124
import Theorems.hex_b2.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3125
import Theorems.hex_53.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3126
import Theorems.hex_82.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3127
import Theorems.hex_ad.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3128
import Theorems.hex_bf.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3129
import Theorems.hex_fc.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3130
import Theorems.hex_f2.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3131
import Theorems.hex_0e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3132
import Theorems.hex_b2.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3133
import Theorems.hex_34.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3134
import Theorems.hex_7c.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3135
import Theorems.hex_ce.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3136
import Theorems.hex_08.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3137
import Theorems.hex_c2.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3138
import Theorems.hex_d7.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3139
import Theorems.hex_bd.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3140
import Theorems.hex_ab.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3141
import Theorems.hex_cc.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3142
import Theorems.hex_ca.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3143
import Theorems.hex_2b.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3144
import Theorems.hex_64.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3145
import Theorems.hex_04.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3146
import Theorems.hex_76.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3147
import Theorems.hex_a3.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3148
import Theorems.hex_01.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3149
import Theorems.hex_f2.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3150

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51511000 <= b) (hhi : b < 51511500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51511250 : b < 51511250 then
    if h_51511120 : b < 51511120 then
      if h_51511060 : b < 51511060 then
        if h_51511030 : b < 51511030 then
          if h_51511010 : b < 51511010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3101 b hb (by omega) (by omega)
          else
            if h_51511020 : b < 51511020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3102 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3103 b hb (by omega) (by omega)
        else
          if h_51511040 : b < 51511040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3104 b hb (by omega) (by omega)
          else
            if h_51511050 : b < 51511050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3105 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3106 b hb (by omega) (by omega)
      else
        if h_51511090 : b < 51511090 then
          if h_51511070 : b < 51511070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3107 b hb (by omega) (by omega)
          else
            if h_51511080 : b < 51511080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3108 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3109 b hb (by omega) (by omega)
        else
          if h_51511100 : b < 51511100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3110 b hb (by omega) (by omega)
          else
            if h_51511110 : b < 51511110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3111 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3112 b hb (by omega) (by omega)
    else
      if h_51511180 : b < 51511180 then
        if h_51511150 : b < 51511150 then
          if h_51511130 : b < 51511130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3113 b hb (by omega) (by omega)
          else
            if h_51511140 : b < 51511140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3114 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3115 b hb (by omega) (by omega)
        else
          if h_51511160 : b < 51511160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3116 b hb (by omega) (by omega)
          else
            if h_51511170 : b < 51511170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3117 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3118 b hb (by omega) (by omega)
      else
        if h_51511210 : b < 51511210 then
          if h_51511190 : b < 51511190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3119 b hb (by omega) (by omega)
          else
            if h_51511200 : b < 51511200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3120 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3121 b hb (by omega) (by omega)
        else
          if h_51511230 : b < 51511230 then
            if h_51511220 : b < 51511220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3122 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3123 b hb (by omega) (by omega)
          else
            if h_51511240 : b < 51511240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3124 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3125 b hb (by omega) (by omega)
  else
    if h_51511370 : b < 51511370 then
      if h_51511310 : b < 51511310 then
        if h_51511280 : b < 51511280 then
          if h_51511260 : b < 51511260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3126 b hb (by omega) (by omega)
          else
            if h_51511270 : b < 51511270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3127 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3128 b hb (by omega) (by omega)
        else
          if h_51511290 : b < 51511290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3129 b hb (by omega) (by omega)
          else
            if h_51511300 : b < 51511300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3130 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3131 b hb (by omega) (by omega)
      else
        if h_51511340 : b < 51511340 then
          if h_51511320 : b < 51511320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3132 b hb (by omega) (by omega)
          else
            if h_51511330 : b < 51511330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3133 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3134 b hb (by omega) (by omega)
        else
          if h_51511350 : b < 51511350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3135 b hb (by omega) (by omega)
          else
            if h_51511360 : b < 51511360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3136 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3137 b hb (by omega) (by omega)
    else
      if h_51511430 : b < 51511430 then
        if h_51511400 : b < 51511400 then
          if h_51511380 : b < 51511380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3138 b hb (by omega) (by omega)
          else
            if h_51511390 : b < 51511390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3139 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3140 b hb (by omega) (by omega)
        else
          if h_51511410 : b < 51511410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3141 b hb (by omega) (by omega)
          else
            if h_51511420 : b < 51511420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3142 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3143 b hb (by omega) (by omega)
      else
        if h_51511460 : b < 51511460 then
          if h_51511440 : b < 51511440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3144 b hb (by omega) (by omega)
          else
            if h_51511450 : b < 51511450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3145 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3146 b hb (by omega) (by omega)
        else
          if h_51511480 : b < 51511480 then
            if h_51511470 : b < 51511470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3147 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3148 b hb (by omega) (by omega)
          else
            if h_51511490 : b < 51511490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3149 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp13_k3150 b hb (by omega) (by omega)
