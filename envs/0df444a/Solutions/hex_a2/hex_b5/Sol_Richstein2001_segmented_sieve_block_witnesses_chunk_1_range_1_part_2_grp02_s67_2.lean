-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s67
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:52:49.509802+00:00
-- url     : https://prove2.me/submissions/a0848721-6acb-4e8c-82bd-ca28b6f7e877

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e7.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3301
import Theorems.hex_4f.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3302
import Theorems.hex_e7.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3303
import Theorems.hex_6c.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3304
import Theorems.hex_1d.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3305
import Theorems.hex_8c.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3306
import Theorems.hex_d7.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3307
import Theorems.hex_03.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3308
import Theorems.hex_a4.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3309
import Theorems.hex_15.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3310
import Theorems.hex_4f.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3311
import Theorems.hex_59.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3312
import Theorems.hex_3c.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3313
import Theorems.hex_62.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3314
import Theorems.hex_da.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3315
import Theorems.hex_85.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3316
import Theorems.hex_89.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3317
import Theorems.hex_09.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3318
import Theorems.hex_5d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3319
import Theorems.hex_b3.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3320
import Theorems.hex_07.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3321
import Theorems.hex_60.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3322
import Theorems.hex_5a.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3323
import Theorems.hex_ea.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3324
import Theorems.hex_0a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3325
import Theorems.hex_50.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3326
import Theorems.hex_61.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3327
import Theorems.hex_30.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3328
import Theorems.hex_3d.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3329
import Theorems.hex_63.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3330
import Theorems.hex_72.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3331
import Theorems.hex_62.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3332
import Theorems.hex_69.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3333
import Theorems.hex_b0.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3334
import Theorems.hex_25.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3335
import Theorems.hex_31.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3336
import Theorems.hex_cb.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3337
import Theorems.hex_f0.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3338
import Theorems.hex_7e.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3339
import Theorems.hex_9e.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3340
import Theorems.hex_0d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3341
import Theorems.hex_73.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3342
import Theorems.hex_75.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3343
import Theorems.hex_41.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3344
import Theorems.hex_5d.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3345
import Theorems.hex_e5.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3346
import Theorems.hex_f7.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3347
import Theorems.hex_1b.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3348
import Theorems.hex_80.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3349
import Theorems.hex_f2.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51073000 <= b) (hhi : b < 51073500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51073250 : b < 51073250 then
    if h_51073120 : b < 51073120 then
      if h_51073060 : b < 51073060 then
        if h_51073030 : b < 51073030 then
          if h_51073010 : b < 51073010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3301 b hb (by omega) (by omega)
          else
            if h_51073020 : b < 51073020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3303 b hb (by omega) (by omega)
        else
          if h_51073040 : b < 51073040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3304 b hb (by omega) (by omega)
          else
            if h_51073050 : b < 51073050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3306 b hb (by omega) (by omega)
      else
        if h_51073090 : b < 51073090 then
          if h_51073070 : b < 51073070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3307 b hb (by omega) (by omega)
          else
            if h_51073080 : b < 51073080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3309 b hb (by omega) (by omega)
        else
          if h_51073100 : b < 51073100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3310 b hb (by omega) (by omega)
          else
            if h_51073110 : b < 51073110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3312 b hb (by omega) (by omega)
    else
      if h_51073180 : b < 51073180 then
        if h_51073150 : b < 51073150 then
          if h_51073130 : b < 51073130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3313 b hb (by omega) (by omega)
          else
            if h_51073140 : b < 51073140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3315 b hb (by omega) (by omega)
        else
          if h_51073160 : b < 51073160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3316 b hb (by omega) (by omega)
          else
            if h_51073170 : b < 51073170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3318 b hb (by omega) (by omega)
      else
        if h_51073210 : b < 51073210 then
          if h_51073190 : b < 51073190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3319 b hb (by omega) (by omega)
          else
            if h_51073200 : b < 51073200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3321 b hb (by omega) (by omega)
        else
          if h_51073230 : b < 51073230 then
            if h_51073220 : b < 51073220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3323 b hb (by omega) (by omega)
          else
            if h_51073240 : b < 51073240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3325 b hb (by omega) (by omega)
  else
    if h_51073370 : b < 51073370 then
      if h_51073310 : b < 51073310 then
        if h_51073280 : b < 51073280 then
          if h_51073260 : b < 51073260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3326 b hb (by omega) (by omega)
          else
            if h_51073270 : b < 51073270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3328 b hb (by omega) (by omega)
        else
          if h_51073290 : b < 51073290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3329 b hb (by omega) (by omega)
          else
            if h_51073300 : b < 51073300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3331 b hb (by omega) (by omega)
      else
        if h_51073340 : b < 51073340 then
          if h_51073320 : b < 51073320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3332 b hb (by omega) (by omega)
          else
            if h_51073330 : b < 51073330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3334 b hb (by omega) (by omega)
        else
          if h_51073350 : b < 51073350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3335 b hb (by omega) (by omega)
          else
            if h_51073360 : b < 51073360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3337 b hb (by omega) (by omega)
    else
      if h_51073430 : b < 51073430 then
        if h_51073400 : b < 51073400 then
          if h_51073380 : b < 51073380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3338 b hb (by omega) (by omega)
          else
            if h_51073390 : b < 51073390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3340 b hb (by omega) (by omega)
        else
          if h_51073410 : b < 51073410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3341 b hb (by omega) (by omega)
          else
            if h_51073420 : b < 51073420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3343 b hb (by omega) (by omega)
      else
        if h_51073460 : b < 51073460 then
          if h_51073440 : b < 51073440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3344 b hb (by omega) (by omega)
          else
            if h_51073450 : b < 51073450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3346 b hb (by omega) (by omega)
        else
          if h_51073480 : b < 51073480 then
            if h_51073470 : b < 51073470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3348 b hb (by omega) (by omega)
          else
            if h_51073490 : b < 51073490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3350 b hb (by omega) (by omega)
