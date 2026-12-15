-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_s08
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:52:08.492576+00:00
-- url     : https://prove2.me/submissions/8bb75357-13b6-4555-a207-daf972d2e502

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_3f.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0351
import Theorems.hex_17.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0352
import Theorems.hex_5b.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0353
import Theorems.hex_a3.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0354
import Theorems.hex_55.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0355
import Theorems.hex_4b.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0356
import Theorems.hex_d9.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0357
import Theorems.hex_42.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0358
import Theorems.hex_41.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0359
import Theorems.hex_b2.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0360
import Theorems.hex_cc.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0361
import Theorems.hex_eb.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0362
import Theorems.hex_04.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0363
import Theorems.hex_22.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0364
import Theorems.hex_91.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0365
import Theorems.hex_b5.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0366
import Theorems.hex_a8.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0367
import Theorems.hex_d9.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0368
import Theorems.hex_0f.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0369
import Theorems.hex_5c.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0370
import Theorems.hex_67.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0371
import Theorems.hex_b2.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0372
import Theorems.hex_06.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0373
import Theorems.hex_84.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0374
import Theorems.hex_62.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0375
import Theorems.hex_53.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0376
import Theorems.hex_aa.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0377
import Theorems.hex_4c.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0378
import Theorems.hex_fb.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0379
import Theorems.hex_c8.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0380
import Theorems.hex_ca.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0381
import Theorems.hex_2b.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0382
import Theorems.hex_4a.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0383
import Theorems.hex_0f.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0384
import Theorems.hex_d9.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0385
import Theorems.hex_9d.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0386
import Theorems.hex_b8.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0387
import Theorems.hex_69.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0388
import Theorems.hex_07.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0389
import Theorems.hex_31.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0390
import Theorems.hex_24.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0391
import Theorems.hex_fd.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0392
import Theorems.hex_9d.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0393
import Theorems.hex_cd.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0394
import Theorems.hex_82.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0395
import Theorems.hex_b1.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0396
import Theorems.hex_fb.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0397
import Theorems.hex_8a.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0398
import Theorems.hex_ed.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0399
import Theorems.hex_f6.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0400

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51723500 <= b) (hhi : b < 51724000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51723750 : b < 51723750 then
    if h_51723620 : b < 51723620 then
      if h_51723560 : b < 51723560 then
        if h_51723530 : b < 51723530 then
          if h_51723510 : b < 51723510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0351 b hb (by omega) (by omega)
          else
            if h_51723520 : b < 51723520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0352 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0353 b hb (by omega) (by omega)
        else
          if h_51723540 : b < 51723540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0354 b hb (by omega) (by omega)
          else
            if h_51723550 : b < 51723550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0355 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0356 b hb (by omega) (by omega)
      else
        if h_51723590 : b < 51723590 then
          if h_51723570 : b < 51723570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0357 b hb (by omega) (by omega)
          else
            if h_51723580 : b < 51723580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0358 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0359 b hb (by omega) (by omega)
        else
          if h_51723600 : b < 51723600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0360 b hb (by omega) (by omega)
          else
            if h_51723610 : b < 51723610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0361 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0362 b hb (by omega) (by omega)
    else
      if h_51723680 : b < 51723680 then
        if h_51723650 : b < 51723650 then
          if h_51723630 : b < 51723630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0363 b hb (by omega) (by omega)
          else
            if h_51723640 : b < 51723640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0364 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0365 b hb (by omega) (by omega)
        else
          if h_51723660 : b < 51723660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0366 b hb (by omega) (by omega)
          else
            if h_51723670 : b < 51723670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0367 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0368 b hb (by omega) (by omega)
      else
        if h_51723710 : b < 51723710 then
          if h_51723690 : b < 51723690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0369 b hb (by omega) (by omega)
          else
            if h_51723700 : b < 51723700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0370 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0371 b hb (by omega) (by omega)
        else
          if h_51723730 : b < 51723730 then
            if h_51723720 : b < 51723720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0372 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0373 b hb (by omega) (by omega)
          else
            if h_51723740 : b < 51723740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0374 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0375 b hb (by omega) (by omega)
  else
    if h_51723870 : b < 51723870 then
      if h_51723810 : b < 51723810 then
        if h_51723780 : b < 51723780 then
          if h_51723760 : b < 51723760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0376 b hb (by omega) (by omega)
          else
            if h_51723770 : b < 51723770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0377 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0378 b hb (by omega) (by omega)
        else
          if h_51723790 : b < 51723790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0379 b hb (by omega) (by omega)
          else
            if h_51723800 : b < 51723800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0380 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0381 b hb (by omega) (by omega)
      else
        if h_51723840 : b < 51723840 then
          if h_51723820 : b < 51723820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0382 b hb (by omega) (by omega)
          else
            if h_51723830 : b < 51723830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0383 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0384 b hb (by omega) (by omega)
        else
          if h_51723850 : b < 51723850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0385 b hb (by omega) (by omega)
          else
            if h_51723860 : b < 51723860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0386 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0387 b hb (by omega) (by omega)
    else
      if h_51723930 : b < 51723930 then
        if h_51723900 : b < 51723900 then
          if h_51723880 : b < 51723880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0388 b hb (by omega) (by omega)
          else
            if h_51723890 : b < 51723890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0389 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0390 b hb (by omega) (by omega)
        else
          if h_51723910 : b < 51723910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0391 b hb (by omega) (by omega)
          else
            if h_51723920 : b < 51723920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0392 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0393 b hb (by omega) (by omega)
      else
        if h_51723960 : b < 51723960 then
          if h_51723940 : b < 51723940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0394 b hb (by omega) (by omega)
          else
            if h_51723950 : b < 51723950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0395 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0396 b hb (by omega) (by omega)
        else
          if h_51723980 : b < 51723980 then
            if h_51723970 : b < 51723970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0397 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0398 b hb (by omega) (by omega)
          else
            if h_51723990 : b < 51723990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0399 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp19_k0400 b hb (by omega) (by omega)
