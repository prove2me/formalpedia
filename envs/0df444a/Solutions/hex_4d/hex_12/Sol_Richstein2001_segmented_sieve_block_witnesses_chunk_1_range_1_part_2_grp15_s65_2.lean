-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s65
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:28:28.946756+00:00
-- url     : https://prove2.me/submissions/84497c4c-9d3f-4d9b-926b-69955304a792

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_2f.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3201
import Theorems.hex_ac.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3202
import Theorems.hex_c7.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3203
import Theorems.hex_be.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3204
import Theorems.hex_12.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3205
import Theorems.hex_1c.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3206
import Theorems.hex_78.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3207
import Theorems.hex_3f.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3208
import Theorems.hex_8a.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3209
import Theorems.hex_60.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3210
import Theorems.hex_01.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3211
import Theorems.hex_53.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3212
import Theorems.hex_b4.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3213
import Theorems.hex_6c.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3214
import Theorems.hex_fb.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3215
import Theorems.hex_30.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3216
import Theorems.hex_7b.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3217
import Theorems.hex_6c.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3218
import Theorems.hex_ef.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3219
import Theorems.hex_87.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3220
import Theorems.hex_e7.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3221
import Theorems.hex_7a.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3222
import Theorems.hex_bf.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3223
import Theorems.hex_a0.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3224
import Theorems.hex_dc.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3225
import Theorems.hex_03.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3226
import Theorems.hex_cb.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3227
import Theorems.hex_94.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3228
import Theorems.hex_26.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3229
import Theorems.hex_04.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3230
import Theorems.hex_13.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3231
import Theorems.hex_a6.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3232
import Theorems.hex_c2.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3233
import Theorems.hex_57.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3234
import Theorems.hex_d7.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3235
import Theorems.hex_eb.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3236
import Theorems.hex_db.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3237
import Theorems.hex_4c.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3238
import Theorems.hex_ea.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3239
import Theorems.hex_23.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3240
import Theorems.hex_5f.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3241
import Theorems.hex_c2.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3242
import Theorems.hex_14.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3243
import Theorems.hex_36.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3244
import Theorems.hex_d8.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3245
import Theorems.hex_d5.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3246
import Theorems.hex_b3.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3247
import Theorems.hex_55.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3248
import Theorems.hex_27.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3249
import Theorems.hex_f7.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3250

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51592000 <= b) (hhi : b < 51592500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51592250 : b < 51592250 then
    if h_51592120 : b < 51592120 then
      if h_51592060 : b < 51592060 then
        if h_51592030 : b < 51592030 then
          if h_51592010 : b < 51592010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3201 b hb (by omega) (by omega)
          else
            if h_51592020 : b < 51592020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3202 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3203 b hb (by omega) (by omega)
        else
          if h_51592040 : b < 51592040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3204 b hb (by omega) (by omega)
          else
            if h_51592050 : b < 51592050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3205 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3206 b hb (by omega) (by omega)
      else
        if h_51592090 : b < 51592090 then
          if h_51592070 : b < 51592070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3207 b hb (by omega) (by omega)
          else
            if h_51592080 : b < 51592080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3208 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3209 b hb (by omega) (by omega)
        else
          if h_51592100 : b < 51592100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3210 b hb (by omega) (by omega)
          else
            if h_51592110 : b < 51592110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3211 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3212 b hb (by omega) (by omega)
    else
      if h_51592180 : b < 51592180 then
        if h_51592150 : b < 51592150 then
          if h_51592130 : b < 51592130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3213 b hb (by omega) (by omega)
          else
            if h_51592140 : b < 51592140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3214 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3215 b hb (by omega) (by omega)
        else
          if h_51592160 : b < 51592160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3216 b hb (by omega) (by omega)
          else
            if h_51592170 : b < 51592170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3217 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3218 b hb (by omega) (by omega)
      else
        if h_51592210 : b < 51592210 then
          if h_51592190 : b < 51592190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3219 b hb (by omega) (by omega)
          else
            if h_51592200 : b < 51592200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3220 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3221 b hb (by omega) (by omega)
        else
          if h_51592230 : b < 51592230 then
            if h_51592220 : b < 51592220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3222 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3223 b hb (by omega) (by omega)
          else
            if h_51592240 : b < 51592240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3224 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3225 b hb (by omega) (by omega)
  else
    if h_51592370 : b < 51592370 then
      if h_51592310 : b < 51592310 then
        if h_51592280 : b < 51592280 then
          if h_51592260 : b < 51592260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3226 b hb (by omega) (by omega)
          else
            if h_51592270 : b < 51592270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3227 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3228 b hb (by omega) (by omega)
        else
          if h_51592290 : b < 51592290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3229 b hb (by omega) (by omega)
          else
            if h_51592300 : b < 51592300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3230 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3231 b hb (by omega) (by omega)
      else
        if h_51592340 : b < 51592340 then
          if h_51592320 : b < 51592320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3232 b hb (by omega) (by omega)
          else
            if h_51592330 : b < 51592330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3233 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3234 b hb (by omega) (by omega)
        else
          if h_51592350 : b < 51592350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3235 b hb (by omega) (by omega)
          else
            if h_51592360 : b < 51592360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3236 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3237 b hb (by omega) (by omega)
    else
      if h_51592430 : b < 51592430 then
        if h_51592400 : b < 51592400 then
          if h_51592380 : b < 51592380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3238 b hb (by omega) (by omega)
          else
            if h_51592390 : b < 51592390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3239 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3240 b hb (by omega) (by omega)
        else
          if h_51592410 : b < 51592410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3241 b hb (by omega) (by omega)
          else
            if h_51592420 : b < 51592420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3242 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3243 b hb (by omega) (by omega)
      else
        if h_51592460 : b < 51592460 then
          if h_51592440 : b < 51592440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3244 b hb (by omega) (by omega)
          else
            if h_51592450 : b < 51592450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3245 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3246 b hb (by omega) (by omega)
        else
          if h_51592480 : b < 51592480 then
            if h_51592470 : b < 51592470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3247 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3248 b hb (by omega) (by omega)
          else
            if h_51592490 : b < 51592490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3249 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k3250 b hb (by omega) (by omega)
