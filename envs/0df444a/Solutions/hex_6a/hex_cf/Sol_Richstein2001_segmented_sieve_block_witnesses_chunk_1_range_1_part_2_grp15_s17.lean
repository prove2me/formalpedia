-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s17
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-14T01:22:35.098784+00:00
-- url     : https://prove2.me/submissions/ecd7fdfe-7619-4a26-9917-17eb19202698

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_1e.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0801
import Theorems.hex_4f.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0802
import Theorems.hex_b6.hex_1c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0803
import Theorems.hex_8f.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0804
import Theorems.hex_78.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0805
import Theorems.hex_06.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0806
import Theorems.hex_c9.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0807
import Theorems.hex_52.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0808
import Theorems.hex_50.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0809
import Theorems.hex_23.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0810
import Theorems.hex_03.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0811
import Theorems.hex_ef.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0812
import Theorems.hex_9e.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0813
import Theorems.hex_f7.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0814
import Theorems.hex_40.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0815
import Theorems.hex_e0.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0816
import Theorems.hex_c4.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0817
import Theorems.hex_e9.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0818
import Theorems.hex_a5.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0819
import Theorems.hex_8e.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0820
import Theorems.hex_3a.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0821
import Theorems.hex_b6.hex_bb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0822
import Theorems.hex_3e.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0823
import Theorems.hex_07.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0824
import Theorems.hex_3c.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0825
import Theorems.hex_f5.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0826
import Theorems.hex_bd.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0827
import Theorems.hex_b5.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0828
import Theorems.hex_85.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0829
import Theorems.hex_1e.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0830
import Theorems.hex_5f.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0831
import Theorems.hex_f8.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0832
import Theorems.hex_23.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0833
import Theorems.hex_60.hex_71.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0834
import Theorems.hex_67.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0835
import Theorems.hex_c6.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0836
import Theorems.hex_a2.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0837
import Theorems.hex_58.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0838
import Theorems.hex_52.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0839
import Theorems.hex_a8.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0840
import Theorems.hex_41.hex_13.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0841
import Theorems.hex_57.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0842
import Theorems.hex_1d.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0843
import Theorems.hex_a7.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0844
import Theorems.hex_cf.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0845
import Theorems.hex_cf.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0846
import Theorems.hex_95.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0847
import Theorems.hex_a2.hex_8e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0848
import Theorems.hex_cc.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0849
import Theorems.hex_92.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_s17` (blocks [51568000, 51568500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 51568000 <= b) (hhi : b < 51568500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 51568250 with h24 | h24
  · rcases Nat.lt_or_ge b 51568130 with h12 | h12
    · rcases Nat.lt_or_ge b 51568070 with h6 | h6
      · rcases Nat.lt_or_ge b 51568040 with h3 | h3
        · rcases Nat.lt_or_ge b 51568020 with h1 | h1
          · rcases Nat.lt_or_ge b 51568010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51568030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568060 with h5 | h5
          · rcases Nat.lt_or_ge b 51568050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51568100 with h9 | h9
        · rcases Nat.lt_or_ge b 51568090 with h8 | h8
          · rcases Nat.lt_or_ge b 51568080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568120 with h11 | h11
          · rcases Nat.lt_or_ge b 51568110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51568190 with h18 | h18
      · rcases Nat.lt_or_ge b 51568160 with h15 | h15
        · rcases Nat.lt_or_ge b 51568150 with h14 | h14
          · rcases Nat.lt_or_ge b 51568140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568180 with h17 | h17
          · rcases Nat.lt_or_ge b 51568170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51568220 with h21 | h21
        · rcases Nat.lt_or_ge b 51568210 with h20 | h20
          · rcases Nat.lt_or_ge b 51568200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568240 with h23 | h23
          · rcases Nat.lt_or_ge b 51568230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 51568380 with h37 | h37
    · rcases Nat.lt_or_ge b 51568320 with h31 | h31
      · rcases Nat.lt_or_ge b 51568290 with h28 | h28
        · rcases Nat.lt_or_ge b 51568270 with h26 | h26
          · rcases Nat.lt_or_ge b 51568260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 51568280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568310 with h30 | h30
          · rcases Nat.lt_or_ge b 51568300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51568350 with h34 | h34
        · rcases Nat.lt_or_ge b 51568340 with h33 | h33
          · rcases Nat.lt_or_ge b 51568330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568370 with h36 | h36
          · rcases Nat.lt_or_ge b 51568360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 51568440 with h43 | h43
      · rcases Nat.lt_or_ge b 51568410 with h40 | h40
        · rcases Nat.lt_or_ge b 51568400 with h39 | h39
          · rcases Nat.lt_or_ge b 51568390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568430 with h42 | h42
          · rcases Nat.lt_or_ge b 51568420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 51568470 with h46 | h46
        · rcases Nat.lt_or_ge b 51568460 with h45 | h45
          · rcases Nat.lt_or_ge b 51568450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 51568490 with h48 | h48
          · rcases Nat.lt_or_ge b 51568480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_2_grp15_k0850 b hb (by omega) (by omega)
