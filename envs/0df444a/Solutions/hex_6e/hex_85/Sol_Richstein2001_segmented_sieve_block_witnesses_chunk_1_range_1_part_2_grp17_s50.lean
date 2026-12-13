-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-13T18:00:36.755405+00:00
-- url     : https://prove2.me/submissions/efd1b6e3-5667-428b-9ef0-fc7ea1d942b9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_fd.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2451
import Theorems.hex_60.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2452
import Theorems.hex_04.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2453
import Theorems.hex_c5.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2454
import Theorems.hex_6b.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2455
import Theorems.hex_0b.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2456
import Theorems.hex_71.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2457
import Theorems.hex_c4.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2458
import Theorems.hex_d4.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2459
import Theorems.hex_ea.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2460
import Theorems.hex_d9.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2461
import Theorems.hex_79.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2462
import Theorems.hex_af.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2463
import Theorems.hex_df.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2464
import Theorems.hex_29.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2465
import Theorems.hex_d8.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2466
import Theorems.hex_54.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2467
import Theorems.hex_c8.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2468
import Theorems.hex_3b.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2469
import Theorems.hex_16.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2470
import Theorems.hex_fa.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2471
import Theorems.hex_bb.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2472
import Theorems.hex_03.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2473
import Theorems.hex_08.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2474
import Theorems.hex_72.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2475
import Theorems.hex_d8.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2476
import Theorems.hex_c5.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2477
import Theorems.hex_2f.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2478
import Theorems.hex_f5.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2479
import Theorems.hex_83.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2480
import Theorems.hex_ea.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2481
import Theorems.hex_77.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2482
import Theorems.hex_20.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2483
import Theorems.hex_8d.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2484
import Theorems.hex_09.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2485
import Theorems.hex_10.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2486
import Theorems.hex_e8.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2487
import Theorems.hex_14.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2488
import Theorems.hex_5e.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2489
import Theorems.hex_d8.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2490
import Theorems.hex_98.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2491
import Theorems.hex_bc.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2492
import Theorems.hex_47.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2493
import Theorems.hex_ee.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2494
import Theorems.hex_43.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2495
import Theorems.hex_44.hex_62.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2496
import Theorems.hex_39.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2497
import Theorems.hex_34.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2498
import Theorems.hex_17.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2499
import Theorems.hex_d2.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2500

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_s50` (blocks [51664500, 51665000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51664500 <= b) (hhi : b < 51665000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51664750 with h24 | h24
  · rcases Nat.lt_or_ge b 51664630 with h12 | h12
    · rcases Nat.lt_or_ge b 51664570 with h6 | h6
      · rcases Nat.lt_or_ge b 51664540 with h3 | h3
        · rcases Nat.lt_or_ge b 51664520 with h1 | h1
          · rcases Nat.lt_or_ge b 51664510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2451 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2452 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51664530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2453 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2454 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664560 with h5 | h5
          · rcases Nat.lt_or_ge b 51664550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2455 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2456 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2457 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51664600 with h9 | h9
        · rcases Nat.lt_or_ge b 51664590 with h8 | h8
          · rcases Nat.lt_or_ge b 51664580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2458 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2459 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2460 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664620 with h11 | h11
          · rcases Nat.lt_or_ge b 51664610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2461 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2462 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2463 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51664690 with h18 | h18
      · rcases Nat.lt_or_ge b 51664660 with h15 | h15
        · rcases Nat.lt_or_ge b 51664650 with h14 | h14
          · rcases Nat.lt_or_ge b 51664640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2464 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2465 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2466 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664680 with h17 | h17
          · rcases Nat.lt_or_ge b 51664670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2467 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2468 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2469 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51664720 with h21 | h21
        · rcases Nat.lt_or_ge b 51664710 with h20 | h20
          · rcases Nat.lt_or_ge b 51664700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2470 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2471 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2472 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664740 with h23 | h23
          · rcases Nat.lt_or_ge b 51664730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2473 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2474 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2475 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51664880 with h37 | h37
    · rcases Nat.lt_or_ge b 51664820 with h31 | h31
      · rcases Nat.lt_or_ge b 51664790 with h28 | h28
        · rcases Nat.lt_or_ge b 51664770 with h26 | h26
          · rcases Nat.lt_or_ge b 51664760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2476 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2477 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51664780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2478 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2479 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664810 with h30 | h30
          · rcases Nat.lt_or_ge b 51664800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2480 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2481 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2482 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51664850 with h34 | h34
        · rcases Nat.lt_or_ge b 51664840 with h33 | h33
          · rcases Nat.lt_or_ge b 51664830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2483 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2484 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2485 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664870 with h36 | h36
          · rcases Nat.lt_or_ge b 51664860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2486 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2487 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2488 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51664940 with h43 | h43
      · rcases Nat.lt_or_ge b 51664910 with h40 | h40
        · rcases Nat.lt_or_ge b 51664900 with h39 | h39
          · rcases Nat.lt_or_ge b 51664890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2489 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2490 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2491 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664930 with h42 | h42
          · rcases Nat.lt_or_ge b 51664920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2492 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2493 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2494 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51664970 with h46 | h46
        · rcases Nat.lt_or_ge b 51664960 with h45 | h45
          · rcases Nat.lt_or_ge b 51664950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2495 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2496 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2497 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51664990 with h48 | h48
          · rcases Nat.lt_or_ge b 51664980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2498 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2499 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp17_k2500 b hb (by omega) (by omega)
