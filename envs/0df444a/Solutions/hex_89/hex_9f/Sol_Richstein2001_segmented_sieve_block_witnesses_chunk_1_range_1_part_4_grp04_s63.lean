-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s63
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T04:44:40.082821+00:00
-- url     : https://prove2.me/submissions/631494f8-b7d2-46b0-b2f8-ecec1dd1080b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_74.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1551
import Theorems.hex_8b.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1552
import Theorems.hex_21.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1553
import Theorems.hex_e0.hex_4a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1554
import Theorems.hex_40.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1555
import Theorems.hex_77.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1556
import Theorems.hex_03.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1557
import Theorems.hex_2f.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1558
import Theorems.hex_d4.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1559
import Theorems.hex_07.hex_ec.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1560
import Theorems.hex_18.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1561
import Theorems.hex_6d.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1562
import Theorems.hex_c9.hex_34.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1563
import Theorems.hex_6f.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1564
import Theorems.hex_a0.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1565
import Theorems.hex_e2.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1566
import Theorems.hex_6d.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1567
import Theorems.hex_e3.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1568
import Theorems.hex_1f.hex_50.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1569
import Theorems.hex_a2.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1570
import Theorems.hex_91.hex_38.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1571
import Theorems.hex_9e.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1572
import Theorems.hex_88.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1573
import Theorems.hex_0b.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1574
import Theorems.hex_e0.hex_c8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1575

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_s63` (blocks [53151000, 53151500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53151000 <= b) (hhi : b < 53151500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53151260 with h12 | h12
  · rcases Nat.lt_or_ge b 53151140 with h6 | h6
    · rcases Nat.lt_or_ge b 53151080 with h3 | h3
      · rcases Nat.lt_or_ge b 53151040 with h1 | h1
        · rcases Nat.lt_or_ge b 53151020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1551 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1552 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53151060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1553 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1554 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151120 with h5 | h5
        · rcases Nat.lt_or_ge b 53151100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1555 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1556 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1557 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53151200 with h9 | h9
      · rcases Nat.lt_or_ge b 53151180 with h8 | h8
        · rcases Nat.lt_or_ge b 53151160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1558 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1559 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1560 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151240 with h11 | h11
        · rcases Nat.lt_or_ge b 53151220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1561 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1562 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1563 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53151380 with h18 | h18
    · rcases Nat.lt_or_ge b 53151320 with h15 | h15
      · rcases Nat.lt_or_ge b 53151300 with h14 | h14
        · rcases Nat.lt_or_ge b 53151280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1564 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1565 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1566 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151360 with h17 | h17
        · rcases Nat.lt_or_ge b 53151340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1567 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1568 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1569 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53151440 with h21 | h21
      · rcases Nat.lt_or_ge b 53151420 with h20 | h20
        · rcases Nat.lt_or_ge b 53151400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1570 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1571 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1572 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53151480 with h23 | h23
        · rcases Nat.lt_or_ge b 53151460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1573 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1574 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp04_k1575 b hb (by omega) (by omega)
