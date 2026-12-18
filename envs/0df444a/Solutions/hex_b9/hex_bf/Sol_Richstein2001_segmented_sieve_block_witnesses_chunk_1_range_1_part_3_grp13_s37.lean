-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s37
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T04:11:52.912231+00:00
-- url     : https://prove2.me/submissions/645dd7e0-2c81-4293-b68d-75533d7d5308

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0f.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0901
import Theorems.hex_0d.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0902
import Theorems.hex_2c.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0903
import Theorems.hex_76.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0904
import Theorems.hex_a8.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0905
import Theorems.hex_eb.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0906
import Theorems.hex_be.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0907
import Theorems.hex_cc.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0908
import Theorems.hex_78.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0909
import Theorems.hex_22.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0910
import Theorems.hex_f8.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0911
import Theorems.hex_40.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0912
import Theorems.hex_bd.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0913
import Theorems.hex_21.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0914
import Theorems.hex_fa.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0915
import Theorems.hex_5a.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0916
import Theorems.hex_74.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0917
import Theorems.hex_6d.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0918
import Theorems.hex_d7.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0919
import Theorems.hex_da.hex_bc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0920
import Theorems.hex_ce.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0921
import Theorems.hex_b9.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0922
import Theorems.hex_12.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0923
import Theorems.hex_72.hex_9d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0924
import Theorems.hex_83.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0925

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_s37` (blocks [52498000, 52498500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52498000 <= b) (hhi : b < 52498500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52498260 with h12 | h12
  · rcases Nat.lt_or_ge b 52498140 with h6 | h6
    · rcases Nat.lt_or_ge b 52498080 with h3 | h3
      · rcases Nat.lt_or_ge b 52498040 with h1 | h1
        · rcases Nat.lt_or_ge b 52498020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0901 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0902 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52498060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0903 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0904 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52498120 with h5 | h5
        · rcases Nat.lt_or_ge b 52498100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0905 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0906 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0907 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52498200 with h9 | h9
      · rcases Nat.lt_or_ge b 52498180 with h8 | h8
        · rcases Nat.lt_or_ge b 52498160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0908 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0909 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0910 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52498240 with h11 | h11
        · rcases Nat.lt_or_ge b 52498220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0911 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0912 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0913 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52498380 with h18 | h18
    · rcases Nat.lt_or_ge b 52498320 with h15 | h15
      · rcases Nat.lt_or_ge b 52498300 with h14 | h14
        · rcases Nat.lt_or_ge b 52498280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0914 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0915 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0916 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52498360 with h17 | h17
        · rcases Nat.lt_or_ge b 52498340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0917 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0918 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0919 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52498440 with h21 | h21
      · rcases Nat.lt_or_ge b 52498420 with h20 | h20
        · rcases Nat.lt_or_ge b 52498400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0920 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0921 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0922 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52498480 with h23 | h23
        · rcases Nat.lt_or_ge b 52498460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0923 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0924 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp13_k0925 b hb (by omega) (by omega)
