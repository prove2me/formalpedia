-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_s65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:27:42.340021+00:00
-- url     : https://prove2.me/submissions/cf80c26c-bb76-4756-971f-c1ebd754cd2f

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fb.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3201
import Theorems.hex_05.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3202
import Theorems.hex_6e.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3203
import Theorems.hex_93.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3204
import Theorems.hex_42.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3205
import Theorems.hex_29.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3206
import Theorems.hex_e5.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3207
import Theorems.hex_cb.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3208
import Theorems.hex_f3.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3209
import Theorems.hex_e1.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3210
import Theorems.hex_b6.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3211
import Theorems.hex_b8.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3212
import Theorems.hex_7c.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3213
import Theorems.hex_cf.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3214
import Theorems.hex_73.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3215
import Theorems.hex_25.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3216
import Theorems.hex_62.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3217
import Theorems.hex_0c.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3218
import Theorems.hex_7c.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3219
import Theorems.hex_2f.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3220
import Theorems.hex_7d.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3221
import Theorems.hex_13.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3222
import Theorems.hex_1f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3223
import Theorems.hex_cc.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3224
import Theorems.hex_b4.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3225
import Theorems.hex_b6.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3226
import Theorems.hex_1d.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3227
import Theorems.hex_14.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3228
import Theorems.hex_a4.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3229
import Theorems.hex_08.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3230
import Theorems.hex_8c.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3231
import Theorems.hex_fc.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3232
import Theorems.hex_55.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3233
import Theorems.hex_ad.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3234
import Theorems.hex_da.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3235
import Theorems.hex_06.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3236
import Theorems.hex_33.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3237
import Theorems.hex_78.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3238
import Theorems.hex_92.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3239
import Theorems.hex_69.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3240
import Theorems.hex_73.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3241
import Theorems.hex_3b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3242
import Theorems.hex_7a.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3243
import Theorems.hex_b9.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3244
import Theorems.hex_9b.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3245
import Theorems.hex_93.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3246
import Theorems.hex_fe.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3247
import Theorems.hex_78.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3248
import Theorems.hex_ca.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3249
import Theorems.hex_ea.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50636000 <= b) (hhi : b < 50636500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50636250 : b < 50636250 then
    if h_50636120 : b < 50636120 then
      if h_50636060 : b < 50636060 then
        if h_50636030 : b < 50636030 then
          if h_50636010 : b < 50636010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3201 b hb (by omega) (by omega)
          else
            if h_50636020 : b < 50636020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3203 b hb (by omega) (by omega)
        else
          if h_50636040 : b < 50636040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3204 b hb (by omega) (by omega)
          else
            if h_50636050 : b < 50636050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3206 b hb (by omega) (by omega)
      else
        if h_50636090 : b < 50636090 then
          if h_50636070 : b < 50636070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3207 b hb (by omega) (by omega)
          else
            if h_50636080 : b < 50636080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3209 b hb (by omega) (by omega)
        else
          if h_50636100 : b < 50636100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3210 b hb (by omega) (by omega)
          else
            if h_50636110 : b < 50636110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3212 b hb (by omega) (by omega)
    else
      if h_50636180 : b < 50636180 then
        if h_50636150 : b < 50636150 then
          if h_50636130 : b < 50636130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3213 b hb (by omega) (by omega)
          else
            if h_50636140 : b < 50636140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3215 b hb (by omega) (by omega)
        else
          if h_50636160 : b < 50636160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3216 b hb (by omega) (by omega)
          else
            if h_50636170 : b < 50636170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3218 b hb (by omega) (by omega)
      else
        if h_50636210 : b < 50636210 then
          if h_50636190 : b < 50636190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3219 b hb (by omega) (by omega)
          else
            if h_50636200 : b < 50636200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3221 b hb (by omega) (by omega)
        else
          if h_50636230 : b < 50636230 then
            if h_50636220 : b < 50636220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3223 b hb (by omega) (by omega)
          else
            if h_50636240 : b < 50636240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3225 b hb (by omega) (by omega)
  else
    if h_50636370 : b < 50636370 then
      if h_50636310 : b < 50636310 then
        if h_50636280 : b < 50636280 then
          if h_50636260 : b < 50636260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3226 b hb (by omega) (by omega)
          else
            if h_50636270 : b < 50636270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3228 b hb (by omega) (by omega)
        else
          if h_50636290 : b < 50636290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3229 b hb (by omega) (by omega)
          else
            if h_50636300 : b < 50636300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3231 b hb (by omega) (by omega)
      else
        if h_50636340 : b < 50636340 then
          if h_50636320 : b < 50636320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3232 b hb (by omega) (by omega)
          else
            if h_50636330 : b < 50636330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3234 b hb (by omega) (by omega)
        else
          if h_50636350 : b < 50636350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3235 b hb (by omega) (by omega)
          else
            if h_50636360 : b < 50636360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3237 b hb (by omega) (by omega)
    else
      if h_50636430 : b < 50636430 then
        if h_50636400 : b < 50636400 then
          if h_50636380 : b < 50636380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3238 b hb (by omega) (by omega)
          else
            if h_50636390 : b < 50636390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3240 b hb (by omega) (by omega)
        else
          if h_50636410 : b < 50636410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3241 b hb (by omega) (by omega)
          else
            if h_50636420 : b < 50636420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3243 b hb (by omega) (by omega)
      else
        if h_50636460 : b < 50636460 then
          if h_50636440 : b < 50636440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3244 b hb (by omega) (by omega)
          else
            if h_50636450 : b < 50636450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3246 b hb (by omega) (by omega)
        else
          if h_50636480 : b < 50636480 then
            if h_50636470 : b < 50636470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3248 b hb (by omega) (by omega)
          else
            if h_50636490 : b < 50636490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k3250 b hb (by omega) (by omega)
