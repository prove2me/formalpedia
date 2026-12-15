-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s10
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T04:37:44.026274+00:00
-- url     : https://prove2.me/submissions/5393c262-b10d-493b-9181-080d5a50a9d4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b2.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0451
import Theorems.hex_3e.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0452
import Theorems.hex_91.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0453
import Theorems.hex_06.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0454
import Theorems.hex_26.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0455
import Theorems.hex_ed.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0456
import Theorems.hex_7d.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0457
import Theorems.hex_4f.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0458
import Theorems.hex_aa.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0459
import Theorems.hex_88.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0460
import Theorems.hex_43.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0461
import Theorems.hex_4f.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0462
import Theorems.hex_d6.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0463
import Theorems.hex_fc.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0464
import Theorems.hex_25.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0465
import Theorems.hex_b4.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0466
import Theorems.hex_fd.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0467
import Theorems.hex_5b.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0468
import Theorems.hex_11.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0469
import Theorems.hex_7e.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0470
import Theorems.hex_05.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0471
import Theorems.hex_ed.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0472
import Theorems.hex_06.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0473
import Theorems.hex_5a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0474
import Theorems.hex_7a.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0475
import Theorems.hex_43.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0476
import Theorems.hex_22.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0477
import Theorems.hex_f0.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0478
import Theorems.hex_3b.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0479
import Theorems.hex_56.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0480
import Theorems.hex_8a.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0481
import Theorems.hex_ed.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0482
import Theorems.hex_54.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0483
import Theorems.hex_1e.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0484
import Theorems.hex_11.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0485
import Theorems.hex_54.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0486
import Theorems.hex_09.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0487
import Theorems.hex_b5.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0488
import Theorems.hex_ba.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0489
import Theorems.hex_6d.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0490
import Theorems.hex_9a.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0491
import Theorems.hex_bc.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0492
import Theorems.hex_36.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0493
import Theorems.hex_67.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0494
import Theorems.hex_b9.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0495
import Theorems.hex_79.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0496
import Theorems.hex_84.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0497
import Theorems.hex_b9.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0498
import Theorems.hex_17.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0499
import Theorems.hex_36.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0500

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51604500 <= b) (hhi : b < 51605000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51604750 : b < 51604750 then
    if h_51604620 : b < 51604620 then
      if h_51604560 : b < 51604560 then
        if h_51604530 : b < 51604530 then
          if h_51604510 : b < 51604510 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0451 b hb (by omega) (by omega)
          else
            if h_51604520 : b < 51604520 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0452 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0453 b hb (by omega) (by omega)
        else
          if h_51604540 : b < 51604540 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0454 b hb (by omega) (by omega)
          else
            if h_51604550 : b < 51604550 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0455 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0456 b hb (by omega) (by omega)
      else
        if h_51604590 : b < 51604590 then
          if h_51604570 : b < 51604570 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0457 b hb (by omega) (by omega)
          else
            if h_51604580 : b < 51604580 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0458 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0459 b hb (by omega) (by omega)
        else
          if h_51604600 : b < 51604600 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0460 b hb (by omega) (by omega)
          else
            if h_51604610 : b < 51604610 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0461 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0462 b hb (by omega) (by omega)
    else
      if h_51604680 : b < 51604680 then
        if h_51604650 : b < 51604650 then
          if h_51604630 : b < 51604630 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0463 b hb (by omega) (by omega)
          else
            if h_51604640 : b < 51604640 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0464 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0465 b hb (by omega) (by omega)
        else
          if h_51604660 : b < 51604660 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0466 b hb (by omega) (by omega)
          else
            if h_51604670 : b < 51604670 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0467 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0468 b hb (by omega) (by omega)
      else
        if h_51604710 : b < 51604710 then
          if h_51604690 : b < 51604690 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0469 b hb (by omega) (by omega)
          else
            if h_51604700 : b < 51604700 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0470 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0471 b hb (by omega) (by omega)
        else
          if h_51604730 : b < 51604730 then
            if h_51604720 : b < 51604720 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0472 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0473 b hb (by omega) (by omega)
          else
            if h_51604740 : b < 51604740 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0474 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0475 b hb (by omega) (by omega)
  else
    if h_51604870 : b < 51604870 then
      if h_51604810 : b < 51604810 then
        if h_51604780 : b < 51604780 then
          if h_51604760 : b < 51604760 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0476 b hb (by omega) (by omega)
          else
            if h_51604770 : b < 51604770 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0477 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0478 b hb (by omega) (by omega)
        else
          if h_51604790 : b < 51604790 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0479 b hb (by omega) (by omega)
          else
            if h_51604800 : b < 51604800 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0480 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0481 b hb (by omega) (by omega)
      else
        if h_51604840 : b < 51604840 then
          if h_51604820 : b < 51604820 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0482 b hb (by omega) (by omega)
          else
            if h_51604830 : b < 51604830 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0483 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0484 b hb (by omega) (by omega)
        else
          if h_51604850 : b < 51604850 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0485 b hb (by omega) (by omega)
          else
            if h_51604860 : b < 51604860 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0486 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0487 b hb (by omega) (by omega)
    else
      if h_51604930 : b < 51604930 then
        if h_51604900 : b < 51604900 then
          if h_51604880 : b < 51604880 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0488 b hb (by omega) (by omega)
          else
            if h_51604890 : b < 51604890 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0489 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0490 b hb (by omega) (by omega)
        else
          if h_51604910 : b < 51604910 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0491 b hb (by omega) (by omega)
          else
            if h_51604920 : b < 51604920 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0492 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0493 b hb (by omega) (by omega)
      else
        if h_51604960 : b < 51604960 then
          if h_51604940 : b < 51604940 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0494 b hb (by omega) (by omega)
          else
            if h_51604950 : b < 51604950 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0495 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0496 b hb (by omega) (by omega)
        else
          if h_51604980 : b < 51604980 then
            if h_51604970 : b < 51604970 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0497 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0498 b hb (by omega) (by omega)
          else
            if h_51604990 : b < 51604990 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0499 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0500 b hb (by omega) (by omega)
