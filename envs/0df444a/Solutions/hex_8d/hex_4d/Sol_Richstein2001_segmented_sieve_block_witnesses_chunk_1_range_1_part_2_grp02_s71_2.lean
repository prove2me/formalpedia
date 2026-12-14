-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_s71
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:52:49.573048+00:00
-- url     : https://prove2.me/submissions/df2c359e-7a8b-4992-b1fa-de6db1f60863

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_db.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3501
import Theorems.hex_67.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3502
import Theorems.hex_5c.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3503
import Theorems.hex_3e.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3504
import Theorems.hex_e0.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3505
import Theorems.hex_06.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3506
import Theorems.hex_87.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3507
import Theorems.hex_10.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3508
import Theorems.hex_73.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3509
import Theorems.hex_86.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3510
import Theorems.hex_e8.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3511
import Theorems.hex_3f.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3512
import Theorems.hex_53.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3513
import Theorems.hex_ac.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3514
import Theorems.hex_1e.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3515
import Theorems.hex_9d.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3516
import Theorems.hex_cc.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3517
import Theorems.hex_f2.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3518
import Theorems.hex_87.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3519
import Theorems.hex_2a.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3520
import Theorems.hex_24.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3521
import Theorems.hex_82.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3522
import Theorems.hex_15.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3523
import Theorems.hex_d5.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3524
import Theorems.hex_d2.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3525
import Theorems.hex_65.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3526
import Theorems.hex_82.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3527
import Theorems.hex_6c.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3528
import Theorems.hex_05.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3529
import Theorems.hex_3d.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3530
import Theorems.hex_c2.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3531
import Theorems.hex_31.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3532
import Theorems.hex_8c.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3533
import Theorems.hex_b8.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3534
import Theorems.hex_38.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3535
import Theorems.hex_72.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3536
import Theorems.hex_12.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3537
import Theorems.hex_f0.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3538
import Theorems.hex_a6.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3539
import Theorems.hex_de.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3540
import Theorems.hex_ff.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3541
import Theorems.hex_22.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3542
import Theorems.hex_32.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3543
import Theorems.hex_1d.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3544
import Theorems.hex_77.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3545
import Theorems.hex_a6.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3546
import Theorems.hex_42.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3547
import Theorems.hex_aa.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3548
import Theorems.hex_03.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3549
import Theorems.hex_82.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3550

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51075000 <= b) (hhi : b < 51075500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_51075250 : b < 51075250 then
    if h_51075120 : b < 51075120 then
      if h_51075060 : b < 51075060 then
        if h_51075030 : b < 51075030 then
          if h_51075010 : b < 51075010 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3501 b hb (by omega) (by omega)
          else
            if h_51075020 : b < 51075020 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3502 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3503 b hb (by omega) (by omega)
        else
          if h_51075040 : b < 51075040 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3504 b hb (by omega) (by omega)
          else
            if h_51075050 : b < 51075050 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3505 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3506 b hb (by omega) (by omega)
      else
        if h_51075090 : b < 51075090 then
          if h_51075070 : b < 51075070 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3507 b hb (by omega) (by omega)
          else
            if h_51075080 : b < 51075080 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3508 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3509 b hb (by omega) (by omega)
        else
          if h_51075100 : b < 51075100 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3510 b hb (by omega) (by omega)
          else
            if h_51075110 : b < 51075110 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3511 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3512 b hb (by omega) (by omega)
    else
      if h_51075180 : b < 51075180 then
        if h_51075150 : b < 51075150 then
          if h_51075130 : b < 51075130 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3513 b hb (by omega) (by omega)
          else
            if h_51075140 : b < 51075140 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3514 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3515 b hb (by omega) (by omega)
        else
          if h_51075160 : b < 51075160 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3516 b hb (by omega) (by omega)
          else
            if h_51075170 : b < 51075170 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3517 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3518 b hb (by omega) (by omega)
      else
        if h_51075210 : b < 51075210 then
          if h_51075190 : b < 51075190 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3519 b hb (by omega) (by omega)
          else
            if h_51075200 : b < 51075200 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3520 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3521 b hb (by omega) (by omega)
        else
          if h_51075230 : b < 51075230 then
            if h_51075220 : b < 51075220 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3522 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3523 b hb (by omega) (by omega)
          else
            if h_51075240 : b < 51075240 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3524 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3525 b hb (by omega) (by omega)
  else
    if h_51075370 : b < 51075370 then
      if h_51075310 : b < 51075310 then
        if h_51075280 : b < 51075280 then
          if h_51075260 : b < 51075260 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3526 b hb (by omega) (by omega)
          else
            if h_51075270 : b < 51075270 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3527 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3528 b hb (by omega) (by omega)
        else
          if h_51075290 : b < 51075290 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3529 b hb (by omega) (by omega)
          else
            if h_51075300 : b < 51075300 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3530 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3531 b hb (by omega) (by omega)
      else
        if h_51075340 : b < 51075340 then
          if h_51075320 : b < 51075320 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3532 b hb (by omega) (by omega)
          else
            if h_51075330 : b < 51075330 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3533 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3534 b hb (by omega) (by omega)
        else
          if h_51075350 : b < 51075350 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3535 b hb (by omega) (by omega)
          else
            if h_51075360 : b < 51075360 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3536 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3537 b hb (by omega) (by omega)
    else
      if h_51075430 : b < 51075430 then
        if h_51075400 : b < 51075400 then
          if h_51075380 : b < 51075380 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3538 b hb (by omega) (by omega)
          else
            if h_51075390 : b < 51075390 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3539 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3540 b hb (by omega) (by omega)
        else
          if h_51075410 : b < 51075410 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3541 b hb (by omega) (by omega)
          else
            if h_51075420 : b < 51075420 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3542 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3543 b hb (by omega) (by omega)
      else
        if h_51075460 : b < 51075460 then
          if h_51075440 : b < 51075440 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3544 b hb (by omega) (by omega)
          else
            if h_51075450 : b < 51075450 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3545 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3546 b hb (by omega) (by omega)
        else
          if h_51075480 : b < 51075480 then
            if h_51075470 : b < 51075470 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3547 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3548 b hb (by omega) (by omega)
          else
            if h_51075490 : b < 51075490 then
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3549 b hb (by omega) (by omega)
            else
              exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp02_k3550 b hb (by omega) (by omega)
