-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_s68
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:55:16.679322+00:00
-- url     : https://prove2.me/submissions/d1a0fb61-c2e2-468c-90f0-9b1d016831b6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_a3.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3351
import Theorems.hex_bb.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3352
import Theorems.hex_fe.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3353
import Theorems.hex_61.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3354
import Theorems.hex_85.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3355
import Theorems.hex_4d.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3356
import Theorems.hex_f5.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3357
import Theorems.hex_83.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3358
import Theorems.hex_f7.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3359
import Theorems.hex_2e.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3360
import Theorems.hex_3a.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3361
import Theorems.hex_c0.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3362
import Theorems.hex_ac.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3363
import Theorems.hex_ad.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3364
import Theorems.hex_57.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3365
import Theorems.hex_f3.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3366
import Theorems.hex_88.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3367
import Theorems.hex_fb.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3368
import Theorems.hex_73.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3369
import Theorems.hex_e3.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3370
import Theorems.hex_ec.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3371
import Theorems.hex_d0.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3372
import Theorems.hex_19.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3373
import Theorems.hex_d9.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3374
import Theorems.hex_16.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3375
import Theorems.hex_d8.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3376
import Theorems.hex_ea.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3377
import Theorems.hex_08.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3378
import Theorems.hex_24.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3379
import Theorems.hex_4b.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3380
import Theorems.hex_00.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3381
import Theorems.hex_8a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3382
import Theorems.hex_c8.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3383
import Theorems.hex_1b.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3384
import Theorems.hex_e7.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3385
import Theorems.hex_6a.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3386
import Theorems.hex_0c.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3387
import Theorems.hex_0a.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3388
import Theorems.hex_d6.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3389
import Theorems.hex_4a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3390
import Theorems.hex_b6.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3391
import Theorems.hex_f9.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3392
import Theorems.hex_ec.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3393
import Theorems.hex_3f.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3394
import Theorems.hex_e3.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3395
import Theorems.hex_14.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3396
import Theorems.hex_44.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3397
import Theorems.hex_73.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3398
import Theorems.hex_1a.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3399
import Theorems.hex_52.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51113500 <= b) (hhi : b < 51114000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51113750 : b < 51113750 then
    if h_51113620 : b < 51113620 then
      if h_51113560 : b < 51113560 then
        if h_51113530 : b < 51113530 then
          if h_51113510 : b < 51113510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3351 b hb (by omega) (by omega)
          else
            if h_51113520 : b < 51113520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3353 b hb (by omega) (by omega)
        else
          if h_51113540 : b < 51113540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3354 b hb (by omega) (by omega)
          else
            if h_51113550 : b < 51113550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3356 b hb (by omega) (by omega)
      else
        if h_51113590 : b < 51113590 then
          if h_51113570 : b < 51113570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3357 b hb (by omega) (by omega)
          else
            if h_51113580 : b < 51113580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3359 b hb (by omega) (by omega)
        else
          if h_51113600 : b < 51113600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3360 b hb (by omega) (by omega)
          else
            if h_51113610 : b < 51113610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3362 b hb (by omega) (by omega)
    else
      if h_51113680 : b < 51113680 then
        if h_51113650 : b < 51113650 then
          if h_51113630 : b < 51113630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3363 b hb (by omega) (by omega)
          else
            if h_51113640 : b < 51113640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3365 b hb (by omega) (by omega)
        else
          if h_51113660 : b < 51113660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3366 b hb (by omega) (by omega)
          else
            if h_51113670 : b < 51113670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3368 b hb (by omega) (by omega)
      else
        if h_51113710 : b < 51113710 then
          if h_51113690 : b < 51113690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3369 b hb (by omega) (by omega)
          else
            if h_51113700 : b < 51113700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3371 b hb (by omega) (by omega)
        else
          if h_51113730 : b < 51113730 then
            if h_51113720 : b < 51113720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3373 b hb (by omega) (by omega)
          else
            if h_51113740 : b < 51113740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3375 b hb (by omega) (by omega)
  else
    if h_51113870 : b < 51113870 then
      if h_51113810 : b < 51113810 then
        if h_51113780 : b < 51113780 then
          if h_51113760 : b < 51113760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3376 b hb (by omega) (by omega)
          else
            if h_51113770 : b < 51113770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3378 b hb (by omega) (by omega)
        else
          if h_51113790 : b < 51113790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3379 b hb (by omega) (by omega)
          else
            if h_51113800 : b < 51113800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3381 b hb (by omega) (by omega)
      else
        if h_51113840 : b < 51113840 then
          if h_51113820 : b < 51113820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3382 b hb (by omega) (by omega)
          else
            if h_51113830 : b < 51113830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3384 b hb (by omega) (by omega)
        else
          if h_51113850 : b < 51113850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3385 b hb (by omega) (by omega)
          else
            if h_51113860 : b < 51113860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3387 b hb (by omega) (by omega)
    else
      if h_51113930 : b < 51113930 then
        if h_51113900 : b < 51113900 then
          if h_51113880 : b < 51113880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3388 b hb (by omega) (by omega)
          else
            if h_51113890 : b < 51113890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3390 b hb (by omega) (by omega)
        else
          if h_51113910 : b < 51113910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3391 b hb (by omega) (by omega)
          else
            if h_51113920 : b < 51113920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3393 b hb (by omega) (by omega)
      else
        if h_51113960 : b < 51113960 then
          if h_51113940 : b < 51113940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3394 b hb (by omega) (by omega)
          else
            if h_51113950 : b < 51113950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3396 b hb (by omega) (by omega)
        else
          if h_51113980 : b < 51113980 then
            if h_51113970 : b < 51113970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3398 b hb (by omega) (by omega)
          else
            if h_51113990 : b < 51113990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp03_k3400 b hb (by omega) (by omega)
