-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s71
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T17:38:35.473205+00:00
-- url     : https://prove2.me/submissions/1e312b3a-6e2c-4865-ace9-4c9205248916

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_65.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1751
import Theorems.hex_4c.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1752
import Theorems.hex_0d.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1753
import Theorems.hex_4c.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1754
import Theorems.hex_ff.hex_b8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1755
import Theorems.hex_5a.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1756
import Theorems.hex_f5.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1757
import Theorems.hex_00.hex_89.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1758
import Theorems.hex_4d.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1759
import Theorems.hex_7f.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1760
import Theorems.hex_b9.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1761
import Theorems.hex_44.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1762
import Theorems.hex_83.hex_c1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1763
import Theorems.hex_a2.hex_87.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1764
import Theorems.hex_19.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1765
import Theorems.hex_3f.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1766
import Theorems.hex_73.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1767
import Theorems.hex_76.hex_be.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1768
import Theorems.hex_a3.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1769
import Theorems.hex_b1.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1770
import Theorems.hex_39.hex_bd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1771
import Theorems.hex_1c.hex_e6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1772
import Theorems.hex_87.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1773
import Theorems.hex_f8.hex_2c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1774
import Theorems.hex_ba.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1775

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_s71` (blocks [52635000, 52635500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52635000 <= b) (hhi : b < 52635500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52635260 with h12 | h12
  · rcases Nat.lt_or_ge b 52635140 with h6 | h6
    · rcases Nat.lt_or_ge b 52635080 with h3 | h3
      · rcases Nat.lt_or_ge b 52635040 with h1 | h1
        · rcases Nat.lt_or_ge b 52635020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1751 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1752 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52635060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1753 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1754 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52635120 with h5 | h5
        · rcases Nat.lt_or_ge b 52635100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1755 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1756 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1757 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52635200 with h9 | h9
      · rcases Nat.lt_or_ge b 52635180 with h8 | h8
        · rcases Nat.lt_or_ge b 52635160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1758 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1759 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1760 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52635240 with h11 | h11
        · rcases Nat.lt_or_ge b 52635220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1761 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1762 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1763 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52635380 with h18 | h18
    · rcases Nat.lt_or_ge b 52635320 with h15 | h15
      · rcases Nat.lt_or_ge b 52635300 with h14 | h14
        · rcases Nat.lt_or_ge b 52635280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1764 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1765 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1766 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52635360 with h17 | h17
        · rcases Nat.lt_or_ge b 52635340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1767 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1768 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1769 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52635440 with h21 | h21
      · rcases Nat.lt_or_ge b 52635420 with h20 | h20
        · rcases Nat.lt_or_ge b 52635400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1770 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1771 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1772 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52635480 with h23 | h23
        · rcases Nat.lt_or_ge b 52635460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1773 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1774 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp16_k1775 b hb (by omega) (by omega)
