-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_s08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T16:14:12.400968+00:00
-- url     : https://prove2.me/submissions/4005e4c3-6a86-4d61-b78f-083646811916

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_59.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0351
import Theorems.hex_98.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0352
import Theorems.hex_b9.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0353
import Theorems.hex_5d.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0354
import Theorems.hex_5f.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0355
import Theorems.hex_96.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0356
import Theorems.hex_cb.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0357
import Theorems.hex_f3.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0358
import Theorems.hex_45.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0359
import Theorems.hex_9b.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0360
import Theorems.hex_97.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0361
import Theorems.hex_0f.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0362
import Theorems.hex_b2.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0363
import Theorems.hex_c1.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0364
import Theorems.hex_62.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0365
import Theorems.hex_53.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0366
import Theorems.hex_cc.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0367
import Theorems.hex_f5.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0368
import Theorems.hex_00.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0369
import Theorems.hex_10.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0370
import Theorems.hex_94.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0371
import Theorems.hex_b5.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0372
import Theorems.hex_60.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0373
import Theorems.hex_9e.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0374
import Theorems.hex_37.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0375
import Theorems.hex_2f.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0376
import Theorems.hex_8e.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0377
import Theorems.hex_96.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0378
import Theorems.hex_0b.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0379
import Theorems.hex_36.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0380
import Theorems.hex_5a.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0381
import Theorems.hex_2c.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0382
import Theorems.hex_0c.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0383
import Theorems.hex_43.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0384
import Theorems.hex_fd.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0385
import Theorems.hex_f8.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0386
import Theorems.hex_43.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0387
import Theorems.hex_98.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0388
import Theorems.hex_d8.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0389
import Theorems.hex_1c.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0390
import Theorems.hex_f1.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0391
import Theorems.hex_ed.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0392
import Theorems.hex_63.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0393
import Theorems.hex_82.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0394
import Theorems.hex_e8.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0395
import Theorems.hex_25.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0396
import Theorems.hex_a2.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0397
import Theorems.hex_b2.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0398
import Theorems.hex_6c.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0399
import Theorems.hex_aa.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50409500 <= b) (hhi : b < 50410000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50409750 : b < 50409750 then
    if h_50409620 : b < 50409620 then
      if h_50409560 : b < 50409560 then
        if h_50409530 : b < 50409530 then
          if h_50409510 : b < 50409510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0351 b hb (by omega) (by omega)
          else
            if h_50409520 : b < 50409520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0353 b hb (by omega) (by omega)
        else
          if h_50409540 : b < 50409540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0354 b hb (by omega) (by omega)
          else
            if h_50409550 : b < 50409550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0356 b hb (by omega) (by omega)
      else
        if h_50409590 : b < 50409590 then
          if h_50409570 : b < 50409570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0357 b hb (by omega) (by omega)
          else
            if h_50409580 : b < 50409580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0359 b hb (by omega) (by omega)
        else
          if h_50409600 : b < 50409600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0360 b hb (by omega) (by omega)
          else
            if h_50409610 : b < 50409610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0362 b hb (by omega) (by omega)
    else
      if h_50409680 : b < 50409680 then
        if h_50409650 : b < 50409650 then
          if h_50409630 : b < 50409630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0363 b hb (by omega) (by omega)
          else
            if h_50409640 : b < 50409640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0365 b hb (by omega) (by omega)
        else
          if h_50409660 : b < 50409660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0366 b hb (by omega) (by omega)
          else
            if h_50409670 : b < 50409670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0368 b hb (by omega) (by omega)
      else
        if h_50409710 : b < 50409710 then
          if h_50409690 : b < 50409690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0369 b hb (by omega) (by omega)
          else
            if h_50409700 : b < 50409700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0371 b hb (by omega) (by omega)
        else
          if h_50409730 : b < 50409730 then
            if h_50409720 : b < 50409720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0373 b hb (by omega) (by omega)
          else
            if h_50409740 : b < 50409740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0375 b hb (by omega) (by omega)
  else
    if h_50409870 : b < 50409870 then
      if h_50409810 : b < 50409810 then
        if h_50409780 : b < 50409780 then
          if h_50409760 : b < 50409760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0376 b hb (by omega) (by omega)
          else
            if h_50409770 : b < 50409770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0378 b hb (by omega) (by omega)
        else
          if h_50409790 : b < 50409790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0379 b hb (by omega) (by omega)
          else
            if h_50409800 : b < 50409800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0381 b hb (by omega) (by omega)
      else
        if h_50409840 : b < 50409840 then
          if h_50409820 : b < 50409820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0382 b hb (by omega) (by omega)
          else
            if h_50409830 : b < 50409830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0384 b hb (by omega) (by omega)
        else
          if h_50409850 : b < 50409850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0385 b hb (by omega) (by omega)
          else
            if h_50409860 : b < 50409860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0387 b hb (by omega) (by omega)
    else
      if h_50409930 : b < 50409930 then
        if h_50409900 : b < 50409900 then
          if h_50409880 : b < 50409880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0388 b hb (by omega) (by omega)
          else
            if h_50409890 : b < 50409890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0390 b hb (by omega) (by omega)
        else
          if h_50409910 : b < 50409910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0391 b hb (by omega) (by omega)
          else
            if h_50409920 : b < 50409920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0393 b hb (by omega) (by omega)
      else
        if h_50409960 : b < 50409960 then
          if h_50409940 : b < 50409940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0394 b hb (by omega) (by omega)
          else
            if h_50409950 : b < 50409950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0396 b hb (by omega) (by omega)
        else
          if h_50409980 : b < 50409980 then
            if h_50409970 : b < 50409970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0398 b hb (by omega) (by omega)
          else
            if h_50409990 : b < 50409990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp09_k0400 b hb (by omega) (by omega)
