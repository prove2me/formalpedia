-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s55
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-06T01:23:17.668482+00:00
-- url     : https://prove2.me/submissions/a38bd1e4-ab82-4e47-bd19-928e7824a9c0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_78.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2701
import Theorems.hex_8c.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2702
import Theorems.hex_75.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2703
import Theorems.hex_e5.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2704
import Theorems.hex_82.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2705
import Theorems.hex_76.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2706
import Theorems.hex_29.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2707
import Theorems.hex_75.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2708
import Theorems.hex_37.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2709
import Theorems.hex_4e.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2710
import Theorems.hex_9d.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2711
import Theorems.hex_49.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2712
import Theorems.hex_0a.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2713
import Theorems.hex_e9.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2714
import Theorems.hex_1f.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2715
import Theorems.hex_d4.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2716
import Theorems.hex_c3.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2717
import Theorems.hex_6d.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2718
import Theorems.hex_da.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2719
import Theorems.hex_0a.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2720
import Theorems.hex_2a.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2721
import Theorems.hex_57.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2722
import Theorems.hex_69.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2723
import Theorems.hex_f9.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2724
import Theorems.hex_2c.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2725
import Theorems.hex_12.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2726
import Theorems.hex_a0.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2727
import Theorems.hex_2e.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2728
import Theorems.hex_8a.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2729
import Theorems.hex_71.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2730
import Theorems.hex_ab.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2731
import Theorems.hex_de.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2732
import Theorems.hex_d8.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2733
import Theorems.hex_dc.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2734
import Theorems.hex_30.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2735
import Theorems.hex_af.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2736
import Theorems.hex_1a.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2737
import Theorems.hex_8a.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2738
import Theorems.hex_0f.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2739
import Theorems.hex_3d.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2740
import Theorems.hex_db.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2741
import Theorems.hex_f7.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2742
import Theorems.hex_8f.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2743
import Theorems.hex_b0.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2744
import Theorems.hex_30.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2745
import Theorems.hex_31.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2746
import Theorems.hex_ec.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2747
import Theorems.hex_10.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2748
import Theorems.hex_45.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2749
import Theorems.hex_8a.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s55` (blocks [50532000, 50532500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50532000 <= b) (hhi : b < 50532500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50532250 with h24 | h24
  · rcases Nat.lt_or_ge b 50532130 with h12 | h12
    · rcases Nat.lt_or_ge b 50532070 with h6 | h6
      · rcases Nat.lt_or_ge b 50532040 with h3 | h3
        · rcases Nat.lt_or_ge b 50532020 with h1 | h1
          · rcases Nat.lt_or_ge b 50532010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2701 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2702 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50532030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2703 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2704 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532060 with h5 | h5
          · rcases Nat.lt_or_ge b 50532050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2705 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2706 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2707 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50532100 with h9 | h9
        · rcases Nat.lt_or_ge b 50532090 with h8 | h8
          · rcases Nat.lt_or_ge b 50532080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2708 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2709 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2710 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532120 with h11 | h11
          · rcases Nat.lt_or_ge b 50532110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2711 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2712 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2713 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50532190 with h18 | h18
      · rcases Nat.lt_or_ge b 50532160 with h15 | h15
        · rcases Nat.lt_or_ge b 50532150 with h14 | h14
          · rcases Nat.lt_or_ge b 50532140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2714 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2715 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2716 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532180 with h17 | h17
          · rcases Nat.lt_or_ge b 50532170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2717 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2718 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2719 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50532220 with h21 | h21
        · rcases Nat.lt_or_ge b 50532210 with h20 | h20
          · rcases Nat.lt_or_ge b 50532200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2720 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2721 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2722 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532240 with h23 | h23
          · rcases Nat.lt_or_ge b 50532230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2723 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2724 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2725 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50532380 with h37 | h37
    · rcases Nat.lt_or_ge b 50532320 with h31 | h31
      · rcases Nat.lt_or_ge b 50532290 with h28 | h28
        · rcases Nat.lt_or_ge b 50532270 with h26 | h26
          · rcases Nat.lt_or_ge b 50532260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2726 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2727 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50532280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2728 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2729 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532310 with h30 | h30
          · rcases Nat.lt_or_ge b 50532300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2730 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2731 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2732 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50532350 with h34 | h34
        · rcases Nat.lt_or_ge b 50532340 with h33 | h33
          · rcases Nat.lt_or_ge b 50532330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2733 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2734 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2735 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532370 with h36 | h36
          · rcases Nat.lt_or_ge b 50532360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2736 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2737 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2738 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50532440 with h43 | h43
      · rcases Nat.lt_or_ge b 50532410 with h40 | h40
        · rcases Nat.lt_or_ge b 50532400 with h39 | h39
          · rcases Nat.lt_or_ge b 50532390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2739 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2740 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2741 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532430 with h42 | h42
          · rcases Nat.lt_or_ge b 50532420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2742 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2743 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2744 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50532470 with h46 | h46
        · rcases Nat.lt_or_ge b 50532460 with h45 | h45
          · rcases Nat.lt_or_ge b 50532450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2745 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2746 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2747 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50532490 with h48 | h48
          · rcases Nat.lt_or_ge b 50532480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2748 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2749 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k2750 b hb (by omega) (by omega)
