-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s90
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:24:51.566639+00:00
-- url     : https://prove2.me/submissions/44b865c4-8a71-47ac-a009-535cb05febcd

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_cd.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4451
import Theorems.hex_bc.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4452
import Theorems.hex_ef.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4453
import Theorems.hex_7d.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4454
import Theorems.hex_7c.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4455
import Theorems.hex_c3.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4456
import Theorems.hex_92.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4457
import Theorems.hex_2f.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4458
import Theorems.hex_e0.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4459
import Theorems.hex_49.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4460
import Theorems.hex_00.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4461
import Theorems.hex_09.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4462
import Theorems.hex_09.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4463
import Theorems.hex_b6.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4464
import Theorems.hex_b7.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4465
import Theorems.hex_24.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4466
import Theorems.hex_3f.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4467
import Theorems.hex_6f.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4468
import Theorems.hex_b7.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4469
import Theorems.hex_92.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4470
import Theorems.hex_31.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4471
import Theorems.hex_ba.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4472
import Theorems.hex_7e.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4473
import Theorems.hex_c5.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4474
import Theorems.hex_f8.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4475
import Theorems.hex_6d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4476
import Theorems.hex_90.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4477
import Theorems.hex_c1.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4478
import Theorems.hex_a5.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4479
import Theorems.hex_e2.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4480
import Theorems.hex_40.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4481
import Theorems.hex_ed.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4482
import Theorems.hex_02.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4483
import Theorems.hex_ad.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4484
import Theorems.hex_4f.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4485
import Theorems.hex_05.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4486
import Theorems.hex_21.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4487
import Theorems.hex_ac.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4488
import Theorems.hex_b5.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4489
import Theorems.hex_5a.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4490
import Theorems.hex_12.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4491
import Theorems.hex_ce.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4492
import Theorems.hex_cf.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4493
import Theorems.hex_2b.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4494
import Theorems.hex_34.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4495
import Theorems.hex_5b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4496
import Theorems.hex_ab.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4497
import Theorems.hex_a7.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4498
import Theorems.hex_e5.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4499
import Theorems.hex_38.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50698000 <= b) (hhi : b < 50698500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50698250 : b < 50698250 then
    if h_50698120 : b < 50698120 then
      if h_50698060 : b < 50698060 then
        if h_50698030 : b < 50698030 then
          if h_50698010 : b < 50698010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4451 b hb (by omega) (by omega)
          else
            if h_50698020 : b < 50698020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4453 b hb (by omega) (by omega)
        else
          if h_50698040 : b < 50698040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4454 b hb (by omega) (by omega)
          else
            if h_50698050 : b < 50698050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4456 b hb (by omega) (by omega)
      else
        if h_50698090 : b < 50698090 then
          if h_50698070 : b < 50698070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4457 b hb (by omega) (by omega)
          else
            if h_50698080 : b < 50698080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4459 b hb (by omega) (by omega)
        else
          if h_50698100 : b < 50698100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4460 b hb (by omega) (by omega)
          else
            if h_50698110 : b < 50698110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4462 b hb (by omega) (by omega)
    else
      if h_50698180 : b < 50698180 then
        if h_50698150 : b < 50698150 then
          if h_50698130 : b < 50698130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4463 b hb (by omega) (by omega)
          else
            if h_50698140 : b < 50698140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4465 b hb (by omega) (by omega)
        else
          if h_50698160 : b < 50698160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4466 b hb (by omega) (by omega)
          else
            if h_50698170 : b < 50698170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4468 b hb (by omega) (by omega)
      else
        if h_50698210 : b < 50698210 then
          if h_50698190 : b < 50698190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4469 b hb (by omega) (by omega)
          else
            if h_50698200 : b < 50698200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4471 b hb (by omega) (by omega)
        else
          if h_50698230 : b < 50698230 then
            if h_50698220 : b < 50698220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4473 b hb (by omega) (by omega)
          else
            if h_50698240 : b < 50698240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4475 b hb (by omega) (by omega)
  else
    if h_50698370 : b < 50698370 then
      if h_50698310 : b < 50698310 then
        if h_50698280 : b < 50698280 then
          if h_50698260 : b < 50698260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4476 b hb (by omega) (by omega)
          else
            if h_50698270 : b < 50698270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4478 b hb (by omega) (by omega)
        else
          if h_50698290 : b < 50698290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4479 b hb (by omega) (by omega)
          else
            if h_50698300 : b < 50698300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4481 b hb (by omega) (by omega)
      else
        if h_50698340 : b < 50698340 then
          if h_50698320 : b < 50698320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4482 b hb (by omega) (by omega)
          else
            if h_50698330 : b < 50698330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4484 b hb (by omega) (by omega)
        else
          if h_50698350 : b < 50698350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4485 b hb (by omega) (by omega)
          else
            if h_50698360 : b < 50698360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4487 b hb (by omega) (by omega)
    else
      if h_50698430 : b < 50698430 then
        if h_50698400 : b < 50698400 then
          if h_50698380 : b < 50698380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4488 b hb (by omega) (by omega)
          else
            if h_50698390 : b < 50698390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4490 b hb (by omega) (by omega)
        else
          if h_50698410 : b < 50698410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4491 b hb (by omega) (by omega)
          else
            if h_50698420 : b < 50698420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4493 b hb (by omega) (by omega)
      else
        if h_50698460 : b < 50698460 then
          if h_50698440 : b < 50698440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4494 b hb (by omega) (by omega)
          else
            if h_50698450 : b < 50698450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4496 b hb (by omega) (by omega)
        else
          if h_50698480 : b < 50698480 then
            if h_50698470 : b < 50698470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4498 b hb (by omega) (by omega)
          else
            if h_50698490 : b < 50698490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4500 b hb (by omega) (by omega)
