-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s70
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T12:03:51.872076+00:00
-- url     : https://prove2.me/submissions/6f4d2588-4583-46bb-affc-57a0036d8a87

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fd.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3451
import Theorems.hex_21.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3452
import Theorems.hex_47.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3453
import Theorems.hex_fe.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3454
import Theorems.hex_60.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3455
import Theorems.hex_14.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3456
import Theorems.hex_e6.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3457
import Theorems.hex_ff.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3458
import Theorems.hex_f7.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3459
import Theorems.hex_78.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3460
import Theorems.hex_cf.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3461
import Theorems.hex_4c.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3462
import Theorems.hex_1f.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3463
import Theorems.hex_48.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3464
import Theorems.hex_60.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3465
import Theorems.hex_b5.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3466
import Theorems.hex_20.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3467
import Theorems.hex_dd.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3468
import Theorems.hex_bc.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3469
import Theorems.hex_ad.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3470
import Theorems.hex_fb.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3471
import Theorems.hex_43.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3472
import Theorems.hex_74.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3473
import Theorems.hex_73.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3474
import Theorems.hex_72.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3475
import Theorems.hex_dd.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3476
import Theorems.hex_22.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3477
import Theorems.hex_2e.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3478
import Theorems.hex_87.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3479
import Theorems.hex_af.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3480
import Theorems.hex_27.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3481
import Theorems.hex_9e.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3482
import Theorems.hex_41.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3483
import Theorems.hex_f1.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3484
import Theorems.hex_b3.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3485
import Theorems.hex_c2.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3486
import Theorems.hex_4e.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3487
import Theorems.hex_34.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3488
import Theorems.hex_61.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3489
import Theorems.hex_5c.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3490
import Theorems.hex_84.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3491
import Theorems.hex_37.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3492
import Theorems.hex_3a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3493
import Theorems.hex_47.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3494
import Theorems.hex_b8.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3495
import Theorems.hex_0f.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3496
import Theorems.hex_e1.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3497
import Theorems.hex_da.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3498
import Theorems.hex_72.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3499
import Theorems.hex_71.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s70` (blocks [51034500, 51035000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51034500 <= b) (hhi : b < 51035000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51034750 with h24 | h24
  · rcases Nat.lt_or_ge b 51034630 with h12 | h12
    · rcases Nat.lt_or_ge b 51034570 with h6 | h6
      · rcases Nat.lt_or_ge b 51034540 with h3 | h3
        · rcases Nat.lt_or_ge b 51034520 with h1 | h1
          · rcases Nat.lt_or_ge b 51034510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51034530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034560 with h5 | h5
          · rcases Nat.lt_or_ge b 51034550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51034600 with h9 | h9
        · rcases Nat.lt_or_ge b 51034590 with h8 | h8
          · rcases Nat.lt_or_ge b 51034580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034620 with h11 | h11
          · rcases Nat.lt_or_ge b 51034610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51034690 with h18 | h18
      · rcases Nat.lt_or_ge b 51034660 with h15 | h15
        · rcases Nat.lt_or_ge b 51034650 with h14 | h14
          · rcases Nat.lt_or_ge b 51034640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034680 with h17 | h17
          · rcases Nat.lt_or_ge b 51034670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51034720 with h21 | h21
        · rcases Nat.lt_or_ge b 51034710 with h20 | h20
          · rcases Nat.lt_or_ge b 51034700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034740 with h23 | h23
          · rcases Nat.lt_or_ge b 51034730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51034880 with h37 | h37
    · rcases Nat.lt_or_ge b 51034820 with h31 | h31
      · rcases Nat.lt_or_ge b 51034790 with h28 | h28
        · rcases Nat.lt_or_ge b 51034770 with h26 | h26
          · rcases Nat.lt_or_ge b 51034760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51034780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034810 with h30 | h30
          · rcases Nat.lt_or_ge b 51034800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51034850 with h34 | h34
        · rcases Nat.lt_or_ge b 51034840 with h33 | h33
          · rcases Nat.lt_or_ge b 51034830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034870 with h36 | h36
          · rcases Nat.lt_or_ge b 51034860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51034940 with h43 | h43
      · rcases Nat.lt_or_ge b 51034910 with h40 | h40
        · rcases Nat.lt_or_ge b 51034900 with h39 | h39
          · rcases Nat.lt_or_ge b 51034890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034930 with h42 | h42
          · rcases Nat.lt_or_ge b 51034920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51034970 with h46 | h46
        · rcases Nat.lt_or_ge b 51034960 with h45 | h45
          · rcases Nat.lt_or_ge b 51034950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51034990 with h48 | h48
          · rcases Nat.lt_or_ge b 51034980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k3500 b hb (by omega) (by omega)
