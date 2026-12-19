-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s69
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T05:19:48.427774+00:00
-- url     : https://prove2.me/submissions/2d76a289-5748-4ce1-a113-3330acc58d67

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_88.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1701
import Theorems.hex_dd.hex_11.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1702
import Theorems.hex_d2.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1703
import Theorems.hex_5d.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1704
import Theorems.hex_a2.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1705
import Theorems.hex_c0.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1706
import Theorems.hex_73.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1707
import Theorems.hex_87.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1708
import Theorems.hex_73.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1709
import Theorems.hex_73.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1710
import Theorems.hex_cd.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1711
import Theorems.hex_f9.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1712
import Theorems.hex_64.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1713
import Theorems.hex_c8.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1714
import Theorems.hex_1c.hex_4b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1715
import Theorems.hex_4c.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1716
import Theorems.hex_ef.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1717
import Theorems.hex_af.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1718
import Theorems.hex_50.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1719
import Theorems.hex_d6.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1720
import Theorems.hex_d2.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1721
import Theorems.hex_dd.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1722
import Theorems.hex_6c.hex_0a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1723
import Theorems.hex_71.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1724
import Theorems.hex_7d.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1725

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s69` (blocks [53154000, 53154500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53154000 <= b) (hhi : b < 53154500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53154260 with h12 | h12
  · rcases Nat.lt_or_ge b 53154140 with h6 | h6
    · rcases Nat.lt_or_ge b 53154080 with h3 | h3
      · rcases Nat.lt_or_ge b 53154040 with h1 | h1
        · rcases Nat.lt_or_ge b 53154020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1701 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1702 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53154060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1703 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1704 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53154120 with h5 | h5
        · rcases Nat.lt_or_ge b 53154100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1705 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1706 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1707 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53154200 with h9 | h9
      · rcases Nat.lt_or_ge b 53154180 with h8 | h8
        · rcases Nat.lt_or_ge b 53154160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1708 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1709 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1710 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53154240 with h11 | h11
        · rcases Nat.lt_or_ge b 53154220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1711 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1712 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1713 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53154380 with h18 | h18
    · rcases Nat.lt_or_ge b 53154320 with h15 | h15
      · rcases Nat.lt_or_ge b 53154300 with h14 | h14
        · rcases Nat.lt_or_ge b 53154280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1714 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1715 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1716 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53154360 with h17 | h17
        · rcases Nat.lt_or_ge b 53154340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1717 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1718 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1719 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53154440 with h21 | h21
      · rcases Nat.lt_or_ge b 53154420 with h20 | h20
        · rcases Nat.lt_or_ge b 53154400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1720 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1721 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1722 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53154480 with h23 | h23
        · rcases Nat.lt_or_ge b 53154460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1723 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1724 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1725 b hb (by omega) (by omega)
