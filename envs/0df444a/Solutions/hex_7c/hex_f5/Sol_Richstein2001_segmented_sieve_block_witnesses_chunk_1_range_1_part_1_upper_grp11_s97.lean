-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s97
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-06T06:09:56.077154+00:00
-- url     : https://prove2.me/submissions/fba72066-a06c-4329-a3da-7690f53cbe67

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b1.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4801
import Theorems.hex_3b.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4802
import Theorems.hex_d4.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4803
import Theorems.hex_22.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4804
import Theorems.hex_3a.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4805
import Theorems.hex_2b.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4806
import Theorems.hex_41.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4807
import Theorems.hex_7e.hex_eb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4808
import Theorems.hex_d7.hex_23.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4809
import Theorems.hex_c4.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4810
import Theorems.hex_dc.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4811
import Theorems.hex_63.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4812
import Theorems.hex_78.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4813
import Theorems.hex_4e.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4814
import Theorems.hex_20.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4815
import Theorems.hex_5a.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4816
import Theorems.hex_20.hex_fc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4817
import Theorems.hex_f7.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4818
import Theorems.hex_e5.hex_14.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4819
import Theorems.hex_c7.hex_e0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4820
import Theorems.hex_e7.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4821
import Theorems.hex_8f.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4822
import Theorems.hex_db.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4823
import Theorems.hex_2d.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4824
import Theorems.hex_bd.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4825
import Theorems.hex_b2.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4826
import Theorems.hex_34.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4827
import Theorems.hex_0b.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4828
import Theorems.hex_e7.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4829
import Theorems.hex_87.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4830
import Theorems.hex_5f.hex_02.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4831
import Theorems.hex_c3.hex_0e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4832
import Theorems.hex_4b.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4833
import Theorems.hex_bd.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4834
import Theorems.hex_21.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4835
import Theorems.hex_22.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4836
import Theorems.hex_63.hex_90.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4837
import Theorems.hex_7c.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4838
import Theorems.hex_09.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4839
import Theorems.hex_35.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4840
import Theorems.hex_f6.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4841
import Theorems.hex_24.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4842
import Theorems.hex_08.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4843
import Theorems.hex_f1.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4844
import Theorems.hex_91.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4845
import Theorems.hex_3e.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4846
import Theorems.hex_96.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4847
import Theorems.hex_96.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4848
import Theorems.hex_74.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4849
import Theorems.hex_c8.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4850

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_s97` (blocks [50553000, 50553500)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50553000 <= b) (hhi : b < 50553500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50553250 with h24 | h24
  · rcases Nat.lt_or_ge b 50553130 with h12 | h12
    · rcases Nat.lt_or_ge b 50553070 with h6 | h6
      · rcases Nat.lt_or_ge b 50553040 with h3 | h3
        · rcases Nat.lt_or_ge b 50553020 with h1 | h1
          · rcases Nat.lt_or_ge b 50553010 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4801 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4802 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50553030 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4803 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4804 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553060 with h5 | h5
          · rcases Nat.lt_or_ge b 50553050 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4805 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4806 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4807 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50553100 with h9 | h9
        · rcases Nat.lt_or_ge b 50553090 with h8 | h8
          · rcases Nat.lt_or_ge b 50553080 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4808 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4809 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4810 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553120 with h11 | h11
          · rcases Nat.lt_or_ge b 50553110 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4811 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4812 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4813 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50553190 with h18 | h18
      · rcases Nat.lt_or_ge b 50553160 with h15 | h15
        · rcases Nat.lt_or_ge b 50553150 with h14 | h14
          · rcases Nat.lt_or_ge b 50553140 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4814 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4815 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4816 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553180 with h17 | h17
          · rcases Nat.lt_or_ge b 50553170 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4817 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4818 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4819 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50553220 with h21 | h21
        · rcases Nat.lt_or_ge b 50553210 with h20 | h20
          · rcases Nat.lt_or_ge b 50553200 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4820 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4821 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4822 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553240 with h23 | h23
          · rcases Nat.lt_or_ge b 50553230 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4823 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4824 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4825 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50553380 with h37 | h37
    · rcases Nat.lt_or_ge b 50553320 with h31 | h31
      · rcases Nat.lt_or_ge b 50553290 with h28 | h28
        · rcases Nat.lt_or_ge b 50553270 with h26 | h26
          · rcases Nat.lt_or_ge b 50553260 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4826 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4827 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50553280 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4828 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4829 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553310 with h30 | h30
          · rcases Nat.lt_or_ge b 50553300 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4830 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4831 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4832 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50553350 with h34 | h34
        · rcases Nat.lt_or_ge b 50553340 with h33 | h33
          · rcases Nat.lt_or_ge b 50553330 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4833 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4834 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4835 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553370 with h36 | h36
          · rcases Nat.lt_or_ge b 50553360 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4836 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4837 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4838 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50553440 with h43 | h43
      · rcases Nat.lt_or_ge b 50553410 with h40 | h40
        · rcases Nat.lt_or_ge b 50553400 with h39 | h39
          · rcases Nat.lt_or_ge b 50553390 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4839 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4840 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4841 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553430 with h42 | h42
          · rcases Nat.lt_or_ge b 50553420 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4842 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4843 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4844 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50553470 with h46 | h46
        · rcases Nat.lt_or_ge b 50553460 with h45 | h45
          · rcases Nat.lt_or_ge b 50553450 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4845 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4846 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4847 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50553490 with h48 | h48
          · rcases Nat.lt_or_ge b 50553480 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4848 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4849 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp11_k4850 b hb (by omega) (by omega)
