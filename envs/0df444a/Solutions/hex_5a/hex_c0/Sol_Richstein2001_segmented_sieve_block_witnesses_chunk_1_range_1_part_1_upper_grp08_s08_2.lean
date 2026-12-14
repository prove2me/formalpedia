-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_s08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:10:30.24305+00:00
-- url     : https://prove2.me/submissions/8e62549f-66dc-4e14-81f4-1076710dbe7a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_74.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0351
import Theorems.hex_1a.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0352
import Theorems.hex_a8.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0353
import Theorems.hex_1f.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0354
import Theorems.hex_cf.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0355
import Theorems.hex_96.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0356
import Theorems.hex_e0.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0357
import Theorems.hex_74.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0358
import Theorems.hex_cd.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0359
import Theorems.hex_3b.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0360
import Theorems.hex_4c.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0361
import Theorems.hex_3a.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0362
import Theorems.hex_e8.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0363
import Theorems.hex_06.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0364
import Theorems.hex_0a.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0365
import Theorems.hex_60.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0366
import Theorems.hex_f2.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0367
import Theorems.hex_8e.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0368
import Theorems.hex_2e.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0369
import Theorems.hex_60.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0370
import Theorems.hex_e6.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0371
import Theorems.hex_df.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0372
import Theorems.hex_01.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0373
import Theorems.hex_b4.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0374
import Theorems.hex_02.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0375
import Theorems.hex_c3.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0376
import Theorems.hex_ff.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0377
import Theorems.hex_81.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0378
import Theorems.hex_07.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0379
import Theorems.hex_93.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0380
import Theorems.hex_ff.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0381
import Theorems.hex_98.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0382
import Theorems.hex_18.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0383
import Theorems.hex_54.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0384
import Theorems.hex_d2.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0385
import Theorems.hex_49.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0386
import Theorems.hex_fc.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0387
import Theorems.hex_64.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0388
import Theorems.hex_44.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0389
import Theorems.hex_9f.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0390
import Theorems.hex_07.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0391
import Theorems.hex_05.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0392
import Theorems.hex_ef.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0393
import Theorems.hex_e3.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0394
import Theorems.hex_12.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0395
import Theorems.hex_f8.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0396
import Theorems.hex_98.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0397
import Theorems.hex_28.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0398
import Theorems.hex_f7.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0399
import Theorems.hex_a3.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50360000 <= b) (hhi : b < 50360500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50360250 : b < 50360250 then
    if h_50360120 : b < 50360120 then
      if h_50360060 : b < 50360060 then
        if h_50360030 : b < 50360030 then
          if h_50360010 : b < 50360010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0351 b hb (by omega) (by omega)
          else
            if h_50360020 : b < 50360020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0353 b hb (by omega) (by omega)
        else
          if h_50360040 : b < 50360040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0354 b hb (by omega) (by omega)
          else
            if h_50360050 : b < 50360050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0356 b hb (by omega) (by omega)
      else
        if h_50360090 : b < 50360090 then
          if h_50360070 : b < 50360070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0357 b hb (by omega) (by omega)
          else
            if h_50360080 : b < 50360080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0359 b hb (by omega) (by omega)
        else
          if h_50360100 : b < 50360100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0360 b hb (by omega) (by omega)
          else
            if h_50360110 : b < 50360110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0362 b hb (by omega) (by omega)
    else
      if h_50360180 : b < 50360180 then
        if h_50360150 : b < 50360150 then
          if h_50360130 : b < 50360130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0363 b hb (by omega) (by omega)
          else
            if h_50360140 : b < 50360140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0365 b hb (by omega) (by omega)
        else
          if h_50360160 : b < 50360160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0366 b hb (by omega) (by omega)
          else
            if h_50360170 : b < 50360170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0368 b hb (by omega) (by omega)
      else
        if h_50360210 : b < 50360210 then
          if h_50360190 : b < 50360190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0369 b hb (by omega) (by omega)
          else
            if h_50360200 : b < 50360200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0371 b hb (by omega) (by omega)
        else
          if h_50360230 : b < 50360230 then
            if h_50360220 : b < 50360220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0373 b hb (by omega) (by omega)
          else
            if h_50360240 : b < 50360240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0375 b hb (by omega) (by omega)
  else
    if h_50360370 : b < 50360370 then
      if h_50360310 : b < 50360310 then
        if h_50360280 : b < 50360280 then
          if h_50360260 : b < 50360260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0376 b hb (by omega) (by omega)
          else
            if h_50360270 : b < 50360270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0378 b hb (by omega) (by omega)
        else
          if h_50360290 : b < 50360290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0379 b hb (by omega) (by omega)
          else
            if h_50360300 : b < 50360300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0381 b hb (by omega) (by omega)
      else
        if h_50360340 : b < 50360340 then
          if h_50360320 : b < 50360320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0382 b hb (by omega) (by omega)
          else
            if h_50360330 : b < 50360330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0384 b hb (by omega) (by omega)
        else
          if h_50360350 : b < 50360350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0385 b hb (by omega) (by omega)
          else
            if h_50360360 : b < 50360360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0387 b hb (by omega) (by omega)
    else
      if h_50360430 : b < 50360430 then
        if h_50360400 : b < 50360400 then
          if h_50360380 : b < 50360380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0388 b hb (by omega) (by omega)
          else
            if h_50360390 : b < 50360390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0390 b hb (by omega) (by omega)
        else
          if h_50360410 : b < 50360410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0391 b hb (by omega) (by omega)
          else
            if h_50360420 : b < 50360420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0393 b hb (by omega) (by omega)
      else
        if h_50360460 : b < 50360460 then
          if h_50360440 : b < 50360440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0394 b hb (by omega) (by omega)
          else
            if h_50360450 : b < 50360450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0396 b hb (by omega) (by omega)
        else
          if h_50360480 : b < 50360480 then
            if h_50360470 : b < 50360470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0398 b hb (by omega) (by omega)
          else
            if h_50360490 : b < 50360490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp08_k0400 b hb (by omega) (by omega)
