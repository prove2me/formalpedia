-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s70
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T06:11:27.935875+00:00
-- url     : https://prove2.me/submissions/553a6839-26fe-49ff-a5ec-9d5d68871e9e

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_23.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1726
import Theorems.hex_7d.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1727
import Theorems.hex_af.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1728
import Theorems.hex_2f.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1729
import Theorems.hex_28.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1730
import Theorems.hex_6c.hex_fe.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1731
import Theorems.hex_9a.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1732
import Theorems.hex_22.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1733
import Theorems.hex_2f.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1734
import Theorems.hex_fc.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1735
import Theorems.hex_bc.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1736
import Theorems.hex_03.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1737
import Theorems.hex_a7.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1738
import Theorems.hex_83.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1739
import Theorems.hex_fb.hex_ca.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1740
import Theorems.hex_06.hex_33.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1741
import Theorems.hex_2e.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1742
import Theorems.hex_ec.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1743
import Theorems.hex_40.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1744
import Theorems.hex_aa.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1745
import Theorems.hex_06.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1746
import Theorems.hex_17.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1747
import Theorems.hex_a6.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1748
import Theorems.hex_cd.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1749
import Theorems.hex_bb.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1750

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_s70` (blocks [52314500, 52315000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52314500 <= b) (hhi : b < 52315000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52314760 with h12 | h12
  · rcases Nat.lt_or_ge b 52314640 with h6 | h6
    · rcases Nat.lt_or_ge b 52314580 with h3 | h3
      · rcases Nat.lt_or_ge b 52314540 with h1 | h1
        · rcases Nat.lt_or_ge b 52314520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1726 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1727 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52314560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1728 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1729 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52314620 with h5 | h5
        · rcases Nat.lt_or_ge b 52314600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1730 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1731 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1732 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52314700 with h9 | h9
      · rcases Nat.lt_or_ge b 52314680 with h8 | h8
        · rcases Nat.lt_or_ge b 52314660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1733 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1734 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1735 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52314740 with h11 | h11
        · rcases Nat.lt_or_ge b 52314720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1736 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1737 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1738 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52314880 with h18 | h18
    · rcases Nat.lt_or_ge b 52314820 with h15 | h15
      · rcases Nat.lt_or_ge b 52314800 with h14 | h14
        · rcases Nat.lt_or_ge b 52314780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1739 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1740 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1741 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52314860 with h17 | h17
        · rcases Nat.lt_or_ge b 52314840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1742 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1743 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1744 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52314940 with h21 | h21
      · rcases Nat.lt_or_ge b 52314920 with h20 | h20
        · rcases Nat.lt_or_ge b 52314900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1745 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1746 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1747 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52314980 with h23 | h23
        · rcases Nat.lt_or_ge b 52314960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1748 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1749 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp08_k1750 b hb (by omega) (by omega)
