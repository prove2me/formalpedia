-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s15
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T08:04:37.874509+00:00
-- url     : https://prove2.me/submissions/8fb52255-f6f7-4cd3-8ae1-83557dddd5f6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_60.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0701
import Theorems.hex_5d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0702
import Theorems.hex_b9.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0703
import Theorems.hex_11.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0704
import Theorems.hex_35.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0705
import Theorems.hex_89.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0706
import Theorems.hex_43.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0707
import Theorems.hex_51.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0708
import Theorems.hex_19.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0709
import Theorems.hex_b3.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0710
import Theorems.hex_5c.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0711
import Theorems.hex_93.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0712
import Theorems.hex_47.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0713
import Theorems.hex_5b.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0714
import Theorems.hex_06.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0715
import Theorems.hex_85.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0716
import Theorems.hex_3d.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0717
import Theorems.hex_bb.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0718
import Theorems.hex_7b.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0719
import Theorems.hex_86.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0720
import Theorems.hex_51.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0721
import Theorems.hex_88.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0722
import Theorems.hex_45.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0723
import Theorems.hex_70.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0724
import Theorems.hex_b8.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0725
import Theorems.hex_c6.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0726
import Theorems.hex_1a.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0727
import Theorems.hex_e8.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0728
import Theorems.hex_ae.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0729
import Theorems.hex_6c.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0730
import Theorems.hex_c3.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0731
import Theorems.hex_46.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0732
import Theorems.hex_15.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0733
import Theorems.hex_5a.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0734
import Theorems.hex_4a.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0735
import Theorems.hex_55.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0736
import Theorems.hex_cc.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0737
import Theorems.hex_0f.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0738
import Theorems.hex_9f.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0739
import Theorems.hex_75.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0740
import Theorems.hex_2f.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0741
import Theorems.hex_cd.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0742
import Theorems.hex_f2.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0743
import Theorems.hex_61.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0744
import Theorems.hex_b6.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0745
import Theorems.hex_5d.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0746
import Theorems.hex_ef.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0747
import Theorems.hex_71.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0748
import Theorems.hex_59.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0749
import Theorems.hex_63.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_s15` (blocks [51007000, 51007500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51007000 <= b) (hhi : b < 51007500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51007250 with h24 | h24
  · rcases Nat.lt_or_ge b 51007130 with h12 | h12
    · rcases Nat.lt_or_ge b 51007070 with h6 | h6
      · rcases Nat.lt_or_ge b 51007040 with h3 | h3
        · rcases Nat.lt_or_ge b 51007020 with h1 | h1
          · rcases Nat.lt_or_ge b 51007010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0701 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0702 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51007030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0703 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0704 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007060 with h5 | h5
          · rcases Nat.lt_or_ge b 51007050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0705 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0706 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0707 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51007100 with h9 | h9
        · rcases Nat.lt_or_ge b 51007090 with h8 | h8
          · rcases Nat.lt_or_ge b 51007080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0708 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0709 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0710 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007120 with h11 | h11
          · rcases Nat.lt_or_ge b 51007110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0711 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0712 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0713 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51007190 with h18 | h18
      · rcases Nat.lt_or_ge b 51007160 with h15 | h15
        · rcases Nat.lt_or_ge b 51007150 with h14 | h14
          · rcases Nat.lt_or_ge b 51007140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0714 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0715 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0716 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007180 with h17 | h17
          · rcases Nat.lt_or_ge b 51007170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0717 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0718 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0719 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51007220 with h21 | h21
        · rcases Nat.lt_or_ge b 51007210 with h20 | h20
          · rcases Nat.lt_or_ge b 51007200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0720 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0721 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0722 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007240 with h23 | h23
          · rcases Nat.lt_or_ge b 51007230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0723 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0724 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0725 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51007380 with h37 | h37
    · rcases Nat.lt_or_ge b 51007320 with h31 | h31
      · rcases Nat.lt_or_ge b 51007290 with h28 | h28
        · rcases Nat.lt_or_ge b 51007270 with h26 | h26
          · rcases Nat.lt_or_ge b 51007260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0726 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0727 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51007280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0728 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0729 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007310 with h30 | h30
          · rcases Nat.lt_or_ge b 51007300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0730 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0731 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0732 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51007350 with h34 | h34
        · rcases Nat.lt_or_ge b 51007340 with h33 | h33
          · rcases Nat.lt_or_ge b 51007330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0733 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0734 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0735 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007370 with h36 | h36
          · rcases Nat.lt_or_ge b 51007360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0736 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0737 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0738 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51007440 with h43 | h43
      · rcases Nat.lt_or_ge b 51007410 with h40 | h40
        · rcases Nat.lt_or_ge b 51007400 with h39 | h39
          · rcases Nat.lt_or_ge b 51007390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0739 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0740 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0741 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007430 with h42 | h42
          · rcases Nat.lt_or_ge b 51007420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0742 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0743 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0744 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51007470 with h46 | h46
        · rcases Nat.lt_or_ge b 51007460 with h45 | h45
          · rcases Nat.lt_or_ge b 51007450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0745 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0746 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0747 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51007490 with h48 | h48
          · rcases Nat.lt_or_ge b 51007480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0748 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0749 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp01_k0750 b hb (by omega) (by omega)
