-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s11
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-05T17:21:53.468736+00:00
-- url     : https://prove2.me/submissions/34317403-fdff-41e1-aba1-2952a2eb33fc

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_48.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0501
import Theorems.hex_99.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0502
import Theorems.hex_a1.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0503
import Theorems.hex_6b.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0504
import Theorems.hex_34.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0505
import Theorems.hex_9f.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0506
import Theorems.hex_7d.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0507
import Theorems.hex_61.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0508
import Theorems.hex_d2.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0509
import Theorems.hex_69.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0510
import Theorems.hex_b0.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0511
import Theorems.hex_b9.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0512
import Theorems.hex_5e.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0513
import Theorems.hex_42.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0514
import Theorems.hex_b1.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0515
import Theorems.hex_e5.hex_2a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0516
import Theorems.hex_f3.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0517
import Theorems.hex_64.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0518
import Theorems.hex_bb.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0519
import Theorems.hex_c9.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0520
import Theorems.hex_cd.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0521
import Theorems.hex_32.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0522
import Theorems.hex_3e.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0523
import Theorems.hex_8d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0524
import Theorems.hex_64.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0525
import Theorems.hex_b4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0526
import Theorems.hex_a3.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0527
import Theorems.hex_83.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0528
import Theorems.hex_98.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0529
import Theorems.hex_15.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0530
import Theorems.hex_ad.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0531
import Theorems.hex_84.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0532
import Theorems.hex_73.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0533
import Theorems.hex_c7.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0534
import Theorems.hex_41.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0535
import Theorems.hex_14.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0536
import Theorems.hex_6e.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0537
import Theorems.hex_52.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0538
import Theorems.hex_59.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0539
import Theorems.hex_dc.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0540
import Theorems.hex_f7.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0541
import Theorems.hex_8f.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0542
import Theorems.hex_1d.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0543
import Theorems.hex_0e.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0544
import Theorems.hex_5f.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0545
import Theorems.hex_ed.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0546
import Theorems.hex_f4.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0547
import Theorems.hex_a2.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0548
import Theorems.hex_0b.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0549
import Theorems.hex_f8.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0550

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s11` (blocks [50658500, 50659000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50658500 <= b) (hhi : b < 50659000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50658750 with h24 | h24
  · rcases Nat.lt_or_ge b 50658630 with h12 | h12
    · rcases Nat.lt_or_ge b 50658570 with h6 | h6
      · rcases Nat.lt_or_ge b 50658540 with h3 | h3
        · rcases Nat.lt_or_ge b 50658520 with h1 | h1
          · rcases Nat.lt_or_ge b 50658510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0501 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0502 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50658530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0503 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0504 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658560 with h5 | h5
          · rcases Nat.lt_or_ge b 50658550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0505 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0506 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0507 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50658600 with h9 | h9
        · rcases Nat.lt_or_ge b 50658590 with h8 | h8
          · rcases Nat.lt_or_ge b 50658580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0508 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0509 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0510 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658620 with h11 | h11
          · rcases Nat.lt_or_ge b 50658610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0511 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0512 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0513 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50658690 with h18 | h18
      · rcases Nat.lt_or_ge b 50658660 with h15 | h15
        · rcases Nat.lt_or_ge b 50658650 with h14 | h14
          · rcases Nat.lt_or_ge b 50658640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0514 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0515 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0516 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658680 with h17 | h17
          · rcases Nat.lt_or_ge b 50658670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0517 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0518 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0519 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50658720 with h21 | h21
        · rcases Nat.lt_or_ge b 50658710 with h20 | h20
          · rcases Nat.lt_or_ge b 50658700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0520 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0521 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0522 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658740 with h23 | h23
          · rcases Nat.lt_or_ge b 50658730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0523 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0524 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0525 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50658880 with h37 | h37
    · rcases Nat.lt_or_ge b 50658820 with h31 | h31
      · rcases Nat.lt_or_ge b 50658790 with h28 | h28
        · rcases Nat.lt_or_ge b 50658770 with h26 | h26
          · rcases Nat.lt_or_ge b 50658760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0526 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0527 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50658780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0528 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0529 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658810 with h30 | h30
          · rcases Nat.lt_or_ge b 50658800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0530 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0531 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0532 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50658850 with h34 | h34
        · rcases Nat.lt_or_ge b 50658840 with h33 | h33
          · rcases Nat.lt_or_ge b 50658830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0533 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0534 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0535 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658870 with h36 | h36
          · rcases Nat.lt_or_ge b 50658860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0536 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0537 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0538 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50658940 with h43 | h43
      · rcases Nat.lt_or_ge b 50658910 with h40 | h40
        · rcases Nat.lt_or_ge b 50658900 with h39 | h39
          · rcases Nat.lt_or_ge b 50658890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0539 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0540 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0541 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658930 with h42 | h42
          · rcases Nat.lt_or_ge b 50658920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0542 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0543 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0544 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50658970 with h46 | h46
        · rcases Nat.lt_or_ge b 50658960 with h45 | h45
          · rcases Nat.lt_or_ge b 50658950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0545 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0546 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0547 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50658990 with h48 | h48
          · rcases Nat.lt_or_ge b 50658980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0548 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0549 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k0550 b hb (by omega) (by omega)
