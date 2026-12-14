-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s69
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T15:11:35.714592+00:00
-- url     : https://prove2.me/submissions/22580ac6-a515-464a-b69c-534783100688

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_8a.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3401
import Theorems.hex_0f.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3402
import Theorems.hex_58.hex_b3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3403
import Theorems.hex_38.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3404
import Theorems.hex_1a.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3405
import Theorems.hex_49.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3406
import Theorems.hex_52.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3407
import Theorems.hex_bb.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3408
import Theorems.hex_f4.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3409
import Theorems.hex_18.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3410
import Theorems.hex_38.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3411
import Theorems.hex_c6.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3412
import Theorems.hex_ad.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3413
import Theorems.hex_0b.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3414
import Theorems.hex_c8.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3415
import Theorems.hex_64.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3416
import Theorems.hex_4e.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3417
import Theorems.hex_20.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3418
import Theorems.hex_15.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3419
import Theorems.hex_a7.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3420
import Theorems.hex_17.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3421
import Theorems.hex_9d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3422
import Theorems.hex_06.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3423
import Theorems.hex_72.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3424
import Theorems.hex_d7.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3425
import Theorems.hex_93.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3426
import Theorems.hex_89.hex_41.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3427
import Theorems.hex_6c.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3428
import Theorems.hex_6b.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3429
import Theorems.hex_12.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3430
import Theorems.hex_85.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3431
import Theorems.hex_55.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3432
import Theorems.hex_2e.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3433
import Theorems.hex_9d.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3434
import Theorems.hex_3d.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3435
import Theorems.hex_c0.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3436
import Theorems.hex_f3.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3437
import Theorems.hex_39.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3438
import Theorems.hex_f7.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3439
import Theorems.hex_32.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3440
import Theorems.hex_a0.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3441
import Theorems.hex_65.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3442
import Theorems.hex_bf.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3443
import Theorems.hex_e3.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3444
import Theorems.hex_d0.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3445
import Theorems.hex_81.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3446
import Theorems.hex_94.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3447
import Theorems.hex_c3.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3448
import Theorems.hex_df.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3449
import Theorems.hex_e5.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s69` (blocks [51834000, 51834500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51834000 <= b) (hhi : b < 51834500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51834250 with h24 | h24
  · rcases Nat.lt_or_ge b 51834130 with h12 | h12
    · rcases Nat.lt_or_ge b 51834070 with h6 | h6
      · rcases Nat.lt_or_ge b 51834040 with h3 | h3
        · rcases Nat.lt_or_ge b 51834020 with h1 | h1
          · rcases Nat.lt_or_ge b 51834010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3401 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3402 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51834030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3403 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3404 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834060 with h5 | h5
          · rcases Nat.lt_or_ge b 51834050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3405 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3406 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3407 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51834100 with h9 | h9
        · rcases Nat.lt_or_ge b 51834090 with h8 | h8
          · rcases Nat.lt_or_ge b 51834080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3408 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3409 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3410 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834120 with h11 | h11
          · rcases Nat.lt_or_ge b 51834110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3411 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3412 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3413 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51834190 with h18 | h18
      · rcases Nat.lt_or_ge b 51834160 with h15 | h15
        · rcases Nat.lt_or_ge b 51834150 with h14 | h14
          · rcases Nat.lt_or_ge b 51834140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3414 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3415 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3416 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834180 with h17 | h17
          · rcases Nat.lt_or_ge b 51834170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3417 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3418 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3419 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51834220 with h21 | h21
        · rcases Nat.lt_or_ge b 51834210 with h20 | h20
          · rcases Nat.lt_or_ge b 51834200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3420 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3421 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3422 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834240 with h23 | h23
          · rcases Nat.lt_or_ge b 51834230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3423 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3424 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3425 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51834380 with h37 | h37
    · rcases Nat.lt_or_ge b 51834320 with h31 | h31
      · rcases Nat.lt_or_ge b 51834290 with h28 | h28
        · rcases Nat.lt_or_ge b 51834270 with h26 | h26
          · rcases Nat.lt_or_ge b 51834260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3426 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3427 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51834280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3428 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3429 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834310 with h30 | h30
          · rcases Nat.lt_or_ge b 51834300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3430 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3431 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3432 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51834350 with h34 | h34
        · rcases Nat.lt_or_ge b 51834340 with h33 | h33
          · rcases Nat.lt_or_ge b 51834330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3433 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3434 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3435 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834370 with h36 | h36
          · rcases Nat.lt_or_ge b 51834360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3436 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3437 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3438 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51834440 with h43 | h43
      · rcases Nat.lt_or_ge b 51834410 with h40 | h40
        · rcases Nat.lt_or_ge b 51834400 with h39 | h39
          · rcases Nat.lt_or_ge b 51834390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3439 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3440 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3441 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834430 with h42 | h42
          · rcases Nat.lt_or_ge b 51834420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3442 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3443 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3444 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51834470 with h46 | h46
        · rcases Nat.lt_or_ge b 51834460 with h45 | h45
          · rcases Nat.lt_or_ge b 51834450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3445 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3446 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3447 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51834490 with h48 | h48
          · rcases Nat.lt_or_ge b 51834480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3448 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3449 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k3450 b hb (by omega) (by omega)
