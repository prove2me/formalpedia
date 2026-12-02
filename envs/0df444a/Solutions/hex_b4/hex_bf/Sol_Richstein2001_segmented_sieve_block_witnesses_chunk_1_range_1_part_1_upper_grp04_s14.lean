-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s14
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T20:14:30.464902+00:00
-- url     : https://prove2.me/submissions/c30ff607-2227-43d7-8740-93ed9399c0f8

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_03.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0651
import Theorems.hex_bc.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0652
import Theorems.hex_14.hex_e1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0653
import Theorems.hex_4c.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0654
import Theorems.hex_34.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0655
import Theorems.hex_b5.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0656
import Theorems.hex_48.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0657
import Theorems.hex_ef.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0658
import Theorems.hex_44.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0659
import Theorems.hex_ba.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0660
import Theorems.hex_f8.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0661
import Theorems.hex_65.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0662
import Theorems.hex_92.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0663
import Theorems.hex_32.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0664
import Theorems.hex_53.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0665
import Theorems.hex_52.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0666
import Theorems.hex_6d.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0667
import Theorems.hex_7b.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0668
import Theorems.hex_73.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0669
import Theorems.hex_b8.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0670
import Theorems.hex_c8.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0671
import Theorems.hex_d0.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0672
import Theorems.hex_71.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0673
import Theorems.hex_d5.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0674
import Theorems.hex_12.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0675
import Theorems.hex_08.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0676
import Theorems.hex_bb.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0677
import Theorems.hex_a0.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0678
import Theorems.hex_95.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0679
import Theorems.hex_a4.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0680
import Theorems.hex_9b.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0681
import Theorems.hex_ef.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0682
import Theorems.hex_9b.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0683
import Theorems.hex_ce.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0684
import Theorems.hex_68.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0685
import Theorems.hex_97.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0686
import Theorems.hex_dc.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0687
import Theorems.hex_1e.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0688
import Theorems.hex_55.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0689
import Theorems.hex_ba.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0690
import Theorems.hex_7a.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0691
import Theorems.hex_ce.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0692
import Theorems.hex_10.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0693
import Theorems.hex_0d.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0694
import Theorems.hex_04.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0695
import Theorems.hex_d0.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0696
import Theorems.hex_d7.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0697
import Theorems.hex_d2.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0698
import Theorems.hex_ae.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0699
import Theorems.hex_e9.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_s14` (blocks [50165000, 50165500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50165000 <= b) (hhi : b < 50165500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50165250 with h24 | h24
  · rcases Nat.lt_or_ge b 50165130 with h12 | h12
    · rcases Nat.lt_or_ge b 50165070 with h6 | h6
      · rcases Nat.lt_or_ge b 50165040 with h3 | h3
        · rcases Nat.lt_or_ge b 50165020 with h1 | h1
          · rcases Nat.lt_or_ge b 50165010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0651 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0652 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50165030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0653 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0654 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165060 with h5 | h5
          · rcases Nat.lt_or_ge b 50165050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0655 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0656 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0657 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50165100 with h9 | h9
        · rcases Nat.lt_or_ge b 50165090 with h8 | h8
          · rcases Nat.lt_or_ge b 50165080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0658 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0659 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0660 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165120 with h11 | h11
          · rcases Nat.lt_or_ge b 50165110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0661 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0662 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0663 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50165190 with h18 | h18
      · rcases Nat.lt_or_ge b 50165160 with h15 | h15
        · rcases Nat.lt_or_ge b 50165150 with h14 | h14
          · rcases Nat.lt_or_ge b 50165140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0664 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0665 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0666 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165180 with h17 | h17
          · rcases Nat.lt_or_ge b 50165170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0667 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0668 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0669 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50165220 with h21 | h21
        · rcases Nat.lt_or_ge b 50165210 with h20 | h20
          · rcases Nat.lt_or_ge b 50165200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0670 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0671 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0672 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165240 with h23 | h23
          · rcases Nat.lt_or_ge b 50165230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0673 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0674 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0675 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50165380 with h37 | h37
    · rcases Nat.lt_or_ge b 50165320 with h31 | h31
      · rcases Nat.lt_or_ge b 50165290 with h28 | h28
        · rcases Nat.lt_or_ge b 50165270 with h26 | h26
          · rcases Nat.lt_or_ge b 50165260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0676 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0677 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50165280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0678 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0679 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165310 with h30 | h30
          · rcases Nat.lt_or_ge b 50165300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0680 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0681 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0682 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50165350 with h34 | h34
        · rcases Nat.lt_or_ge b 50165340 with h33 | h33
          · rcases Nat.lt_or_ge b 50165330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0683 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0684 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0685 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165370 with h36 | h36
          · rcases Nat.lt_or_ge b 50165360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0686 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0687 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0688 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50165440 with h43 | h43
      · rcases Nat.lt_or_ge b 50165410 with h40 | h40
        · rcases Nat.lt_or_ge b 50165400 with h39 | h39
          · rcases Nat.lt_or_ge b 50165390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0689 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0690 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0691 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165430 with h42 | h42
          · rcases Nat.lt_or_ge b 50165420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0692 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0693 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0694 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50165470 with h46 | h46
        · rcases Nat.lt_or_ge b 50165460 with h45 | h45
          · rcases Nat.lt_or_ge b 50165450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0695 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0696 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0697 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50165490 with h48 | h48
          · rcases Nat.lt_or_ge b 50165480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0698 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0699 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp04_k0700 b hb (by omega) (by omega)
