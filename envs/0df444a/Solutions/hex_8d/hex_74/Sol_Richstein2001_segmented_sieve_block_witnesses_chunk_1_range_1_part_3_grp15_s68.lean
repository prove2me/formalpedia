-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s68
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T06:01:35.733522+00:00
-- url     : https://prove2.me/submissions/7c1b8ae9-a047-4f81-b8bf-6ec2d7d0b9f5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_60.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1676
import Theorems.hex_45.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1677
import Theorems.hex_5f.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1678
import Theorems.hex_6d.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1679
import Theorems.hex_c2.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1680
import Theorems.hex_1d.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1681
import Theorems.hex_92.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1682
import Theorems.hex_90.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1683
import Theorems.hex_ef.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1684
import Theorems.hex_74.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1685
import Theorems.hex_30.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1686
import Theorems.hex_a0.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1687
import Theorems.hex_17.hex_0d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1688
import Theorems.hex_bf.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1689
import Theorems.hex_45.hex_64.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1690
import Theorems.hex_ca.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1691
import Theorems.hex_66.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1692
import Theorems.hex_71.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1693
import Theorems.hex_ca.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1694
import Theorems.hex_54.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1695
import Theorems.hex_c7.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1696
import Theorems.hex_7b.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1697
import Theorems.hex_1e.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1698
import Theorems.hex_8d.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1699
import Theorems.hex_05.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1700

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_s68` (blocks [52593500, 52594000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52593500 <= b) (hhi : b < 52594000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52593760 with h12 | h12
  · rcases Nat.lt_or_ge b 52593640 with h6 | h6
    · rcases Nat.lt_or_ge b 52593580 with h3 | h3
      · rcases Nat.lt_or_ge b 52593540 with h1 | h1
        · rcases Nat.lt_or_ge b 52593520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1676 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1677 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52593560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1678 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1679 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52593620 with h5 | h5
        · rcases Nat.lt_or_ge b 52593600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1680 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1681 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1682 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52593700 with h9 | h9
      · rcases Nat.lt_or_ge b 52593680 with h8 | h8
        · rcases Nat.lt_or_ge b 52593660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1683 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1684 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1685 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52593740 with h11 | h11
        · rcases Nat.lt_or_ge b 52593720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1686 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1687 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1688 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52593880 with h18 | h18
    · rcases Nat.lt_or_ge b 52593820 with h15 | h15
      · rcases Nat.lt_or_ge b 52593800 with h14 | h14
        · rcases Nat.lt_or_ge b 52593780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1689 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1690 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1691 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52593860 with h17 | h17
        · rcases Nat.lt_or_ge b 52593840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1692 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1693 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1694 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52593940 with h21 | h21
      · rcases Nat.lt_or_ge b 52593920 with h20 | h20
        · rcases Nat.lt_or_ge b 52593900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1695 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1696 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1697 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52593980 with h23 | h23
        · rcases Nat.lt_or_ge b 52593960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1698 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1699 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp15_k1700 b hb (by omega) (by omega)
