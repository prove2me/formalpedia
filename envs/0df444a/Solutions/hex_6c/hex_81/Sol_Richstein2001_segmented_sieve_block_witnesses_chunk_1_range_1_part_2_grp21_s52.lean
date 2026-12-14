-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s52
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T14:06:43.366528+00:00
-- url     : https://prove2.me/submissions/01ceff8e-b585-4a69-b94f-9b89b2d70181

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dd.hex_a7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2551
import Theorems.hex_a5.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2552
import Theorems.hex_6b.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2553
import Theorems.hex_6f.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2554
import Theorems.hex_8a.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2555
import Theorems.hex_d4.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2556
import Theorems.hex_80.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2557
import Theorems.hex_6b.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2558
import Theorems.hex_83.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2559
import Theorems.hex_8c.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2560
import Theorems.hex_b7.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2561
import Theorems.hex_20.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2562
import Theorems.hex_17.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2563
import Theorems.hex_bf.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2564
import Theorems.hex_3a.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2565
import Theorems.hex_12.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2566
import Theorems.hex_ca.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2567
import Theorems.hex_05.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2568
import Theorems.hex_41.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2569
import Theorems.hex_88.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2570
import Theorems.hex_ea.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2571
import Theorems.hex_50.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2572
import Theorems.hex_b1.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2573
import Theorems.hex_f8.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2574
import Theorems.hex_7a.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2575
import Theorems.hex_80.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2576
import Theorems.hex_cf.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2577
import Theorems.hex_28.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2578
import Theorems.hex_af.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2579
import Theorems.hex_91.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2580
import Theorems.hex_3b.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2581
import Theorems.hex_5a.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2582
import Theorems.hex_6e.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2583
import Theorems.hex_3f.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2584
import Theorems.hex_0c.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2585
import Theorems.hex_d5.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2586
import Theorems.hex_02.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2587
import Theorems.hex_bb.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2588
import Theorems.hex_96.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2589
import Theorems.hex_4c.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2590
import Theorems.hex_16.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2591
import Theorems.hex_7b.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2592
import Theorems.hex_07.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2593
import Theorems.hex_15.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2594
import Theorems.hex_1e.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2595
import Theorems.hex_a1.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2596
import Theorems.hex_a4.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2597
import Theorems.hex_3a.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2598
import Theorems.hex_f4.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2599
import Theorems.hex_a1.hex_5a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2600

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_s52` (blocks [51825500, 51826000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51825500 <= b) (hhi : b < 51826000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51825750 with h24 | h24
  · rcases Nat.lt_or_ge b 51825630 with h12 | h12
    · rcases Nat.lt_or_ge b 51825570 with h6 | h6
      · rcases Nat.lt_or_ge b 51825540 with h3 | h3
        · rcases Nat.lt_or_ge b 51825520 with h1 | h1
          · rcases Nat.lt_or_ge b 51825510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2551 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2552 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51825530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2553 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2554 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825560 with h5 | h5
          · rcases Nat.lt_or_ge b 51825550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2555 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2556 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2557 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51825600 with h9 | h9
        · rcases Nat.lt_or_ge b 51825590 with h8 | h8
          · rcases Nat.lt_or_ge b 51825580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2558 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2559 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2560 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825620 with h11 | h11
          · rcases Nat.lt_or_ge b 51825610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2561 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2562 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2563 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51825690 with h18 | h18
      · rcases Nat.lt_or_ge b 51825660 with h15 | h15
        · rcases Nat.lt_or_ge b 51825650 with h14 | h14
          · rcases Nat.lt_or_ge b 51825640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2564 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2565 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2566 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825680 with h17 | h17
          · rcases Nat.lt_or_ge b 51825670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2567 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2568 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2569 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51825720 with h21 | h21
        · rcases Nat.lt_or_ge b 51825710 with h20 | h20
          · rcases Nat.lt_or_ge b 51825700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2570 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2571 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2572 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825740 with h23 | h23
          · rcases Nat.lt_or_ge b 51825730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2573 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2574 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2575 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51825880 with h37 | h37
    · rcases Nat.lt_or_ge b 51825820 with h31 | h31
      · rcases Nat.lt_or_ge b 51825790 with h28 | h28
        · rcases Nat.lt_or_ge b 51825770 with h26 | h26
          · rcases Nat.lt_or_ge b 51825760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2576 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2577 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51825780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2578 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2579 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825810 with h30 | h30
          · rcases Nat.lt_or_ge b 51825800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2580 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2581 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2582 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51825850 with h34 | h34
        · rcases Nat.lt_or_ge b 51825840 with h33 | h33
          · rcases Nat.lt_or_ge b 51825830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2583 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2584 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2585 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825870 with h36 | h36
          · rcases Nat.lt_or_ge b 51825860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2586 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2587 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2588 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51825940 with h43 | h43
      · rcases Nat.lt_or_ge b 51825910 with h40 | h40
        · rcases Nat.lt_or_ge b 51825900 with h39 | h39
          · rcases Nat.lt_or_ge b 51825890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2589 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2590 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2591 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825930 with h42 | h42
          · rcases Nat.lt_or_ge b 51825920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2592 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2593 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2594 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51825970 with h46 | h46
        · rcases Nat.lt_or_ge b 51825960 with h45 | h45
          · rcases Nat.lt_or_ge b 51825950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2595 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2596 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2597 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51825990 with h48 | h48
          · rcases Nat.lt_or_ge b 51825980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2598 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2599 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp21_k2600 b hb (by omega) (by omega)
