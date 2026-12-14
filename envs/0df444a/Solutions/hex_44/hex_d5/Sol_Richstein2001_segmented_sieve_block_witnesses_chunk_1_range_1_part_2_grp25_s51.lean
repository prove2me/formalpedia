-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s51
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T21:28:52.157827+00:00
-- url     : https://prove2.me/submissions/c5ac9997-8e08-4b6e-96e7-b583f0e017da

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_62.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2501
import Theorems.hex_6a.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2502
import Theorems.hex_9b.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2503
import Theorems.hex_45.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2504
import Theorems.hex_69.hex_36.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2505
import Theorems.hex_71.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2506
import Theorems.hex_6f.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2507
import Theorems.hex_29.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2508
import Theorems.hex_c8.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2509
import Theorems.hex_14.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2510
import Theorems.hex_df.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2511
import Theorems.hex_60.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2512
import Theorems.hex_8e.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2513
import Theorems.hex_8f.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2514
import Theorems.hex_dc.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2515
import Theorems.hex_45.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2516
import Theorems.hex_5f.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2517
import Theorems.hex_5c.hex_1d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2518
import Theorems.hex_ea.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2519
import Theorems.hex_cd.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2520
import Theorems.hex_19.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2521
import Theorems.hex_94.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2522
import Theorems.hex_8d.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2523
import Theorems.hex_c7.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2524
import Theorems.hex_02.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2525
import Theorems.hex_9b.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2526
import Theorems.hex_9f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2527
import Theorems.hex_f0.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2528
import Theorems.hex_39.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2529
import Theorems.hex_e2.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2530
import Theorems.hex_7b.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2531
import Theorems.hex_cd.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2532
import Theorems.hex_22.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2533
import Theorems.hex_b1.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2534
import Theorems.hex_68.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2535
import Theorems.hex_63.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2536
import Theorems.hex_82.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2537
import Theorems.hex_56.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2538
import Theorems.hex_47.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2539
import Theorems.hex_e1.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2540
import Theorems.hex_d7.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2541
import Theorems.hex_aa.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2542
import Theorems.hex_21.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2543
import Theorems.hex_36.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2544
import Theorems.hex_ae.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2545
import Theorems.hex_7c.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2546
import Theorems.hex_6d.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2547
import Theorems.hex_10.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2548
import Theorems.hex_7f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2549
import Theorems.hex_81.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_s51` (blocks [51985000, 51985500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51985000 <= b) (hhi : b < 51985500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51985250 with h24 | h24
  · rcases Nat.lt_or_ge b 51985130 with h12 | h12
    · rcases Nat.lt_or_ge b 51985070 with h6 | h6
      · rcases Nat.lt_or_ge b 51985040 with h3 | h3
        · rcases Nat.lt_or_ge b 51985020 with h1 | h1
          · rcases Nat.lt_or_ge b 51985010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51985030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985060 with h5 | h5
          · rcases Nat.lt_or_ge b 51985050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51985100 with h9 | h9
        · rcases Nat.lt_or_ge b 51985090 with h8 | h8
          · rcases Nat.lt_or_ge b 51985080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985120 with h11 | h11
          · rcases Nat.lt_or_ge b 51985110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51985190 with h18 | h18
      · rcases Nat.lt_or_ge b 51985160 with h15 | h15
        · rcases Nat.lt_or_ge b 51985150 with h14 | h14
          · rcases Nat.lt_or_ge b 51985140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985180 with h17 | h17
          · rcases Nat.lt_or_ge b 51985170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51985220 with h21 | h21
        · rcases Nat.lt_or_ge b 51985210 with h20 | h20
          · rcases Nat.lt_or_ge b 51985200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985240 with h23 | h23
          · rcases Nat.lt_or_ge b 51985230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51985380 with h37 | h37
    · rcases Nat.lt_or_ge b 51985320 with h31 | h31
      · rcases Nat.lt_or_ge b 51985290 with h28 | h28
        · rcases Nat.lt_or_ge b 51985270 with h26 | h26
          · rcases Nat.lt_or_ge b 51985260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51985280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985310 with h30 | h30
          · rcases Nat.lt_or_ge b 51985300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51985350 with h34 | h34
        · rcases Nat.lt_or_ge b 51985340 with h33 | h33
          · rcases Nat.lt_or_ge b 51985330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985370 with h36 | h36
          · rcases Nat.lt_or_ge b 51985360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51985440 with h43 | h43
      · rcases Nat.lt_or_ge b 51985410 with h40 | h40
        · rcases Nat.lt_or_ge b 51985400 with h39 | h39
          · rcases Nat.lt_or_ge b 51985390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985430 with h42 | h42
          · rcases Nat.lt_or_ge b 51985420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51985470 with h46 | h46
        · rcases Nat.lt_or_ge b 51985460 with h45 | h45
          · rcases Nat.lt_or_ge b 51985450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51985490 with h48 | h48
          · rcases Nat.lt_or_ge b 51985480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp25_k2550 b hb (by omega) (by omega)
