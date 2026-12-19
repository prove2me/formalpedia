-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s71
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T12:57:19.65507+00:00
-- url     : https://prove2.me/submissions/95a26e4b-c93e-44f3-9d53-db3e9783d6a5

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_dd.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1751
import Theorems.hex_84.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1752
import Theorems.hex_77.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1753
import Theorems.hex_a3.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1754
import Theorems.hex_33.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1755
import Theorems.hex_76.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1756
import Theorems.hex_81.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1757
import Theorems.hex_76.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1758
import Theorems.hex_9f.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1759
import Theorems.hex_69.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1760
import Theorems.hex_16.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1761
import Theorems.hex_14.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1762
import Theorems.hex_45.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1763
import Theorems.hex_f0.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1764
import Theorems.hex_bb.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1765
import Theorems.hex_71.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1766
import Theorems.hex_04.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1767
import Theorems.hex_5d.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1768
import Theorems.hex_bd.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1769
import Theorems.hex_d7.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1770
import Theorems.hex_92.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1771
import Theorems.hex_68.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1772
import Theorems.hex_94.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1773
import Theorems.hex_e7.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1774
import Theorems.hex_36.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1775

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s71` (blocks [53315000, 53315500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53315000 <= b) (hhi : b < 53315500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53315260 with h12 | h12
  · rcases Nat.lt_or_ge b 53315140 with h6 | h6
    · rcases Nat.lt_or_ge b 53315080 with h3 | h3
      · rcases Nat.lt_or_ge b 53315040 with h1 | h1
        · rcases Nat.lt_or_ge b 53315020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1751 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1752 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53315060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1753 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1754 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53315120 with h5 | h5
        · rcases Nat.lt_or_ge b 53315100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1755 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1756 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1757 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53315200 with h9 | h9
      · rcases Nat.lt_or_ge b 53315180 with h8 | h8
        · rcases Nat.lt_or_ge b 53315160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1758 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1759 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1760 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53315240 with h11 | h11
        · rcases Nat.lt_or_ge b 53315220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1761 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1762 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1763 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53315380 with h18 | h18
    · rcases Nat.lt_or_ge b 53315320 with h15 | h15
      · rcases Nat.lt_or_ge b 53315300 with h14 | h14
        · rcases Nat.lt_or_ge b 53315280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1764 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1765 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1766 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53315360 with h17 | h17
        · rcases Nat.lt_or_ge b 53315340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1767 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1768 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1769 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53315440 with h21 | h21
      · rcases Nat.lt_or_ge b 53315420 with h20 | h20
        · rcases Nat.lt_or_ge b 53315400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1770 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1771 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1772 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53315480 with h23 | h23
        · rcases Nat.lt_or_ge b 53315460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1773 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1774 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k1775 b hb (by omega) (by omega)
