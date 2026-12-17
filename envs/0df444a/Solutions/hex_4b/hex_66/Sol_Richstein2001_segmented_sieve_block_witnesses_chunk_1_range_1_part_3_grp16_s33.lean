-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s33
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T10:16:31.209718+00:00
-- url     : https://prove2.me/submissions/547a69ff-292f-4db1-90d4-8cb1d0cc4493

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_72.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0801
import Theorems.hex_b1.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0802
import Theorems.hex_25.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0803
import Theorems.hex_19.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0804
import Theorems.hex_2f.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0805
import Theorems.hex_f1.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0806
import Theorems.hex_d8.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0807
import Theorems.hex_80.hex_1e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0808
import Theorems.hex_5e.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0809
import Theorems.hex_64.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0810
import Theorems.hex_63.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0811
import Theorems.hex_8b.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0812
import Theorems.hex_6c.hex_d8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0813
import Theorems.hex_ea.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0814
import Theorems.hex_9e.hex_c5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0815
import Theorems.hex_ab.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0816
import Theorems.hex_8b.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0817
import Theorems.hex_90.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0818
import Theorems.hex_23.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0819
import Theorems.hex_ec.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0820
import Theorems.hex_75.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0821
import Theorems.hex_77.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0822
import Theorems.hex_02.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0823
import Theorems.hex_b3.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0824
import Theorems.hex_54.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0825

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s33` (blocks [52616000, 52616500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52616000 <= b) (hhi : b < 52616500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52616260 with h12 | h12
  · rcases Nat.lt_or_ge b 52616140 with h6 | h6
    · rcases Nat.lt_or_ge b 52616080 with h3 | h3
      · rcases Nat.lt_or_ge b 52616040 with h1 | h1
        · rcases Nat.lt_or_ge b 52616020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0801 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0802 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52616060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0803 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0804 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52616120 with h5 | h5
        · rcases Nat.lt_or_ge b 52616100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0805 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0806 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0807 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52616200 with h9 | h9
      · rcases Nat.lt_or_ge b 52616180 with h8 | h8
        · rcases Nat.lt_or_ge b 52616160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0808 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0809 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0810 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52616240 with h11 | h11
        · rcases Nat.lt_or_ge b 52616220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0811 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0812 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0813 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52616380 with h18 | h18
    · rcases Nat.lt_or_ge b 52616320 with h15 | h15
      · rcases Nat.lt_or_ge b 52616300 with h14 | h14
        · rcases Nat.lt_or_ge b 52616280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0814 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0815 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0816 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52616360 with h17 | h17
        · rcases Nat.lt_or_ge b 52616340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0817 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0818 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0819 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52616440 with h21 | h21
      · rcases Nat.lt_or_ge b 52616420 with h20 | h20
        · rcases Nat.lt_or_ge b 52616400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0820 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0821 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0822 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52616480 with h23 | h23
        · rcases Nat.lt_or_ge b 52616460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0823 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0824 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k0825 b hb (by omega) (by omega)
