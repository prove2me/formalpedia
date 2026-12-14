-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s15
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T09:30:42.483291+00:00
-- url     : https://prove2.me/submissions/048c433b-70ae-4e94-9326-84b06bc94430

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_29.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0701
import Theorems.hex_48.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0702
import Theorems.hex_4c.hex_ed.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0703
import Theorems.hex_1a.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0704
import Theorems.hex_ec.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0705
import Theorems.hex_50.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0706
import Theorems.hex_b0.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0707
import Theorems.hex_19.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0708
import Theorems.hex_39.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0709
import Theorems.hex_8e.hex_3f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0710
import Theorems.hex_90.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0711
import Theorems.hex_e7.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0712
import Theorems.hex_4e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0713
import Theorems.hex_17.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0714
import Theorems.hex_42.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0715
import Theorems.hex_2e.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0716
import Theorems.hex_3c.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0717
import Theorems.hex_7f.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0718
import Theorems.hex_7c.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0719
import Theorems.hex_fc.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0720
import Theorems.hex_bd.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0721
import Theorems.hex_96.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0722
import Theorems.hex_47.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0723
import Theorems.hex_63.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0724
import Theorems.hex_f6.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0725
import Theorems.hex_76.hex_82.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0726
import Theorems.hex_79.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0727
import Theorems.hex_e0.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0728
import Theorems.hex_ca.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0729
import Theorems.hex_88.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0730
import Theorems.hex_a2.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0731
import Theorems.hex_89.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0732
import Theorems.hex_53.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0733
import Theorems.hex_a5.hex_3b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0734
import Theorems.hex_7d.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0735
import Theorems.hex_76.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0736
import Theorems.hex_7b.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0737
import Theorems.hex_1b.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0738
import Theorems.hex_19.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0739
import Theorems.hex_84.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0740
import Theorems.hex_eb.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0741
import Theorems.hex_ad.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0742
import Theorems.hex_ef.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0743
import Theorems.hex_ed.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0744
import Theorems.hex_ec.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0745
import Theorems.hex_b9.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0746
import Theorems.hex_f9.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0747
import Theorems.hex_e8.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0748
import Theorems.hex_78.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0749
import Theorems.hex_22.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_s15` (blocks [51607000, 51607500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51607000 <= b) (hhi : b < 51607500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51607250 with h24 | h24
  · rcases Nat.lt_or_ge b 51607130 with h12 | h12
    · rcases Nat.lt_or_ge b 51607070 with h6 | h6
      · rcases Nat.lt_or_ge b 51607040 with h3 | h3
        · rcases Nat.lt_or_ge b 51607020 with h1 | h1
          · rcases Nat.lt_or_ge b 51607010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0701 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0702 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51607030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0703 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0704 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607060 with h5 | h5
          · rcases Nat.lt_or_ge b 51607050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0705 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0706 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0707 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51607100 with h9 | h9
        · rcases Nat.lt_or_ge b 51607090 with h8 | h8
          · rcases Nat.lt_or_ge b 51607080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0708 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0709 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0710 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607120 with h11 | h11
          · rcases Nat.lt_or_ge b 51607110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0711 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0712 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0713 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51607190 with h18 | h18
      · rcases Nat.lt_or_ge b 51607160 with h15 | h15
        · rcases Nat.lt_or_ge b 51607150 with h14 | h14
          · rcases Nat.lt_or_ge b 51607140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0714 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0715 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0716 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607180 with h17 | h17
          · rcases Nat.lt_or_ge b 51607170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0717 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0718 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0719 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51607220 with h21 | h21
        · rcases Nat.lt_or_ge b 51607210 with h20 | h20
          · rcases Nat.lt_or_ge b 51607200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0720 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0721 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0722 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607240 with h23 | h23
          · rcases Nat.lt_or_ge b 51607230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0723 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0724 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0725 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51607380 with h37 | h37
    · rcases Nat.lt_or_ge b 51607320 with h31 | h31
      · rcases Nat.lt_or_ge b 51607290 with h28 | h28
        · rcases Nat.lt_or_ge b 51607270 with h26 | h26
          · rcases Nat.lt_or_ge b 51607260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0726 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0727 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51607280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0728 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0729 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607310 with h30 | h30
          · rcases Nat.lt_or_ge b 51607300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0730 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0731 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0732 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51607350 with h34 | h34
        · rcases Nat.lt_or_ge b 51607340 with h33 | h33
          · rcases Nat.lt_or_ge b 51607330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0733 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0734 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0735 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607370 with h36 | h36
          · rcases Nat.lt_or_ge b 51607360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0736 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0737 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0738 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51607440 with h43 | h43
      · rcases Nat.lt_or_ge b 51607410 with h40 | h40
        · rcases Nat.lt_or_ge b 51607400 with h39 | h39
          · rcases Nat.lt_or_ge b 51607390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0739 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0740 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0741 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607430 with h42 | h42
          · rcases Nat.lt_or_ge b 51607420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0742 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0743 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0744 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51607470 with h46 | h46
        · rcases Nat.lt_or_ge b 51607460 with h45 | h45
          · rcases Nat.lt_or_ge b 51607450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0745 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0746 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0747 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51607490 with h48 | h48
          · rcases Nat.lt_or_ge b 51607480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0748 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0749 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp16_k0750 b hb (by omega) (by omega)
