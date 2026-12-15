-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_s67
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:55:45.192711+00:00
-- url     : https://prove2.me/submissions/4ebe9a5c-7d9f-4434-8c13-cc563b771afd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_84.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3301
import Theorems.hex_23.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3302
import Theorems.hex_b8.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3303
import Theorems.hex_c0.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3304
import Theorems.hex_ab.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3305
import Theorems.hex_42.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3306
import Theorems.hex_fd.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3307
import Theorems.hex_52.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3308
import Theorems.hex_4a.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3309
import Theorems.hex_45.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3310
import Theorems.hex_3e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3311
import Theorems.hex_3d.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3312
import Theorems.hex_49.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3313
import Theorems.hex_d4.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3314
import Theorems.hex_48.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3315
import Theorems.hex_9e.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3316
import Theorems.hex_88.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3317
import Theorems.hex_27.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3318
import Theorems.hex_52.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3319
import Theorems.hex_b7.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3320
import Theorems.hex_75.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3321
import Theorems.hex_7c.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3322
import Theorems.hex_f2.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3323
import Theorems.hex_8b.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3324
import Theorems.hex_69.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3325
import Theorems.hex_b6.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3326
import Theorems.hex_d2.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3327
import Theorems.hex_f3.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3328
import Theorems.hex_3f.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3329
import Theorems.hex_91.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3330
import Theorems.hex_1b.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3331
import Theorems.hex_38.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3332
import Theorems.hex_4f.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3333
import Theorems.hex_0c.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3334
import Theorems.hex_1b.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3335
import Theorems.hex_13.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3336
import Theorems.hex_52.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3337
import Theorems.hex_15.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3338
import Theorems.hex_9c.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3339
import Theorems.hex_78.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3340
import Theorems.hex_19.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3341
import Theorems.hex_36.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3342
import Theorems.hex_71.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3343
import Theorems.hex_e3.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3344
import Theorems.hex_5e.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3345
import Theorems.hex_41.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3346
import Theorems.hex_c8.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3347
import Theorems.hex_63.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3348
import Theorems.hex_36.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3349
import Theorems.hex_ec.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3350

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50934000 <= b) (hhi : b < 50934500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50934250 : b < 50934250 then
    if h_50934120 : b < 50934120 then
      if h_50934060 : b < 50934060 then
        if h_50934030 : b < 50934030 then
          if h_50934010 : b < 50934010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3301 b hb (by omega) (by omega)
          else
            if h_50934020 : b < 50934020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3302 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3303 b hb (by omega) (by omega)
        else
          if h_50934040 : b < 50934040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3304 b hb (by omega) (by omega)
          else
            if h_50934050 : b < 50934050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3305 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3306 b hb (by omega) (by omega)
      else
        if h_50934090 : b < 50934090 then
          if h_50934070 : b < 50934070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3307 b hb (by omega) (by omega)
          else
            if h_50934080 : b < 50934080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3308 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3309 b hb (by omega) (by omega)
        else
          if h_50934100 : b < 50934100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3310 b hb (by omega) (by omega)
          else
            if h_50934110 : b < 50934110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3311 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3312 b hb (by omega) (by omega)
    else
      if h_50934180 : b < 50934180 then
        if h_50934150 : b < 50934150 then
          if h_50934130 : b < 50934130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3313 b hb (by omega) (by omega)
          else
            if h_50934140 : b < 50934140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3314 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3315 b hb (by omega) (by omega)
        else
          if h_50934160 : b < 50934160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3316 b hb (by omega) (by omega)
          else
            if h_50934170 : b < 50934170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3317 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3318 b hb (by omega) (by omega)
      else
        if h_50934210 : b < 50934210 then
          if h_50934190 : b < 50934190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3319 b hb (by omega) (by omega)
          else
            if h_50934200 : b < 50934200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3320 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3321 b hb (by omega) (by omega)
        else
          if h_50934230 : b < 50934230 then
            if h_50934220 : b < 50934220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3322 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3323 b hb (by omega) (by omega)
          else
            if h_50934240 : b < 50934240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3324 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3325 b hb (by omega) (by omega)
  else
    if h_50934370 : b < 50934370 then
      if h_50934310 : b < 50934310 then
        if h_50934280 : b < 50934280 then
          if h_50934260 : b < 50934260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3326 b hb (by omega) (by omega)
          else
            if h_50934270 : b < 50934270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3327 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3328 b hb (by omega) (by omega)
        else
          if h_50934290 : b < 50934290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3329 b hb (by omega) (by omega)
          else
            if h_50934300 : b < 50934300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3330 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3331 b hb (by omega) (by omega)
      else
        if h_50934340 : b < 50934340 then
          if h_50934320 : b < 50934320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3332 b hb (by omega) (by omega)
          else
            if h_50934330 : b < 50934330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3333 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3334 b hb (by omega) (by omega)
        else
          if h_50934350 : b < 50934350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3335 b hb (by omega) (by omega)
          else
            if h_50934360 : b < 50934360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3336 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3337 b hb (by omega) (by omega)
    else
      if h_50934430 : b < 50934430 then
        if h_50934400 : b < 50934400 then
          if h_50934380 : b < 50934380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3338 b hb (by omega) (by omega)
          else
            if h_50934390 : b < 50934390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3339 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3340 b hb (by omega) (by omega)
        else
          if h_50934410 : b < 50934410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3341 b hb (by omega) (by omega)
          else
            if h_50934420 : b < 50934420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3342 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3343 b hb (by omega) (by omega)
      else
        if h_50934460 : b < 50934460 then
          if h_50934440 : b < 50934440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3344 b hb (by omega) (by omega)
          else
            if h_50934450 : b < 50934450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3345 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3346 b hb (by omega) (by omega)
        else
          if h_50934480 : b < 50934480 then
            if h_50934470 : b < 50934470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3347 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3348 b hb (by omega) (by omega)
          else
            if h_50934490 : b < 50934490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3349 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp19_k3350 b hb (by omega) (by omega)
