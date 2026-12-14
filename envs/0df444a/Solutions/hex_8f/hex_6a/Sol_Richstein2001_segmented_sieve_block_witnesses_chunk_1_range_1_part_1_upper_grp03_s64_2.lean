-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_s64
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:56:24.500136+00:00
-- url     : https://prove2.me/submissions/71535fa4-5351-457a-9fe5-be91c78a30c1

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_10.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3151
import Theorems.hex_1c.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3152
import Theorems.hex_d1.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3153
import Theorems.hex_42.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3154
import Theorems.hex_d8.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3155
import Theorems.hex_c0.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3156
import Theorems.hex_63.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3157
import Theorems.hex_48.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3158
import Theorems.hex_3c.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3159
import Theorems.hex_48.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3160
import Theorems.hex_8d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3161
import Theorems.hex_dd.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3162
import Theorems.hex_50.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3163
import Theorems.hex_e6.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3164
import Theorems.hex_ca.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3165
import Theorems.hex_ea.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3166
import Theorems.hex_a4.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3167
import Theorems.hex_b4.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3168
import Theorems.hex_0e.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3169
import Theorems.hex_0a.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3170
import Theorems.hex_e2.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3171
import Theorems.hex_4a.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3172
import Theorems.hex_c0.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3173
import Theorems.hex_ad.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3174
import Theorems.hex_17.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3175
import Theorems.hex_1f.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3176
import Theorems.hex_8a.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3177
import Theorems.hex_f7.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3178
import Theorems.hex_1a.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3179
import Theorems.hex_1a.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3180
import Theorems.hex_d4.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3181
import Theorems.hex_e3.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3182
import Theorems.hex_81.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3183
import Theorems.hex_d1.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3184
import Theorems.hex_06.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3185
import Theorems.hex_c4.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3186
import Theorems.hex_e5.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3187
import Theorems.hex_4a.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3188
import Theorems.hex_e4.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3189
import Theorems.hex_2e.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3190
import Theorems.hex_8d.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3191
import Theorems.hex_90.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3192
import Theorems.hex_9c.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3193
import Theorems.hex_c8.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3194
import Theorems.hex_a7.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3195
import Theorems.hex_49.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3196
import Theorems.hex_3d.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3197
import Theorems.hex_5a.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3198
import Theorems.hex_50.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3199
import Theorems.hex_7e.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3200

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50140500 <= b) (hhi : b < 50141000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50140750 : b < 50140750 then
    if h_50140620 : b < 50140620 then
      if h_50140560 : b < 50140560 then
        if h_50140530 : b < 50140530 then
          if h_50140510 : b < 50140510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3151 b hb (by omega) (by omega)
          else
            if h_50140520 : b < 50140520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3152 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3153 b hb (by omega) (by omega)
        else
          if h_50140540 : b < 50140540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3154 b hb (by omega) (by omega)
          else
            if h_50140550 : b < 50140550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3155 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3156 b hb (by omega) (by omega)
      else
        if h_50140590 : b < 50140590 then
          if h_50140570 : b < 50140570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3157 b hb (by omega) (by omega)
          else
            if h_50140580 : b < 50140580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3158 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3159 b hb (by omega) (by omega)
        else
          if h_50140600 : b < 50140600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3160 b hb (by omega) (by omega)
          else
            if h_50140610 : b < 50140610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3161 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3162 b hb (by omega) (by omega)
    else
      if h_50140680 : b < 50140680 then
        if h_50140650 : b < 50140650 then
          if h_50140630 : b < 50140630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3163 b hb (by omega) (by omega)
          else
            if h_50140640 : b < 50140640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3164 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3165 b hb (by omega) (by omega)
        else
          if h_50140660 : b < 50140660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3166 b hb (by omega) (by omega)
          else
            if h_50140670 : b < 50140670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3167 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3168 b hb (by omega) (by omega)
      else
        if h_50140710 : b < 50140710 then
          if h_50140690 : b < 50140690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3169 b hb (by omega) (by omega)
          else
            if h_50140700 : b < 50140700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3170 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3171 b hb (by omega) (by omega)
        else
          if h_50140730 : b < 50140730 then
            if h_50140720 : b < 50140720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3172 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3173 b hb (by omega) (by omega)
          else
            if h_50140740 : b < 50140740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3174 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3175 b hb (by omega) (by omega)
  else
    if h_50140870 : b < 50140870 then
      if h_50140810 : b < 50140810 then
        if h_50140780 : b < 50140780 then
          if h_50140760 : b < 50140760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3176 b hb (by omega) (by omega)
          else
            if h_50140770 : b < 50140770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3177 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3178 b hb (by omega) (by omega)
        else
          if h_50140790 : b < 50140790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3179 b hb (by omega) (by omega)
          else
            if h_50140800 : b < 50140800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3180 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3181 b hb (by omega) (by omega)
      else
        if h_50140840 : b < 50140840 then
          if h_50140820 : b < 50140820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3182 b hb (by omega) (by omega)
          else
            if h_50140830 : b < 50140830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3183 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3184 b hb (by omega) (by omega)
        else
          if h_50140850 : b < 50140850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3185 b hb (by omega) (by omega)
          else
            if h_50140860 : b < 50140860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3186 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3187 b hb (by omega) (by omega)
    else
      if h_50140930 : b < 50140930 then
        if h_50140900 : b < 50140900 then
          if h_50140880 : b < 50140880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3188 b hb (by omega) (by omega)
          else
            if h_50140890 : b < 50140890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3189 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3190 b hb (by omega) (by omega)
        else
          if h_50140910 : b < 50140910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3191 b hb (by omega) (by omega)
          else
            if h_50140920 : b < 50140920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3192 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3193 b hb (by omega) (by omega)
      else
        if h_50140960 : b < 50140960 then
          if h_50140940 : b < 50140940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3194 b hb (by omega) (by omega)
          else
            if h_50140950 : b < 50140950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3195 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3196 b hb (by omega) (by omega)
        else
          if h_50140980 : b < 50140980 then
            if h_50140970 : b < 50140970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3197 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3198 b hb (by omega) (by omega)
          else
            if h_50140990 : b < 50140990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3199 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k3200 b hb (by omega) (by omega)
