-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s31
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-19T11:13:47.05271+00:00
-- url     : https://prove2.me/submissions/8ecea4b9-918d-4548-94c8-34833a9a6fb2

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_04.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0751
import Theorems.hex_3a.hex_6b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0752
import Theorems.hex_90.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0753
import Theorems.hex_2e.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0754
import Theorems.hex_e9.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0755
import Theorems.hex_e8.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0756
import Theorems.hex_2c.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0757
import Theorems.hex_bd.hex_ad.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0758
import Theorems.hex_10.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0759
import Theorems.hex_79.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0760
import Theorems.hex_87.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0761
import Theorems.hex_79.hex_53.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0762
import Theorems.hex_7d.hex_2e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0763
import Theorems.hex_98.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0764
import Theorems.hex_d4.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0765
import Theorems.hex_0e.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0766
import Theorems.hex_ce.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0767
import Theorems.hex_b7.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0768
import Theorems.hex_2b.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0769
import Theorems.hex_97.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0770
import Theorems.hex_f4.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0771
import Theorems.hex_a9.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0772
import Theorems.hex_ce.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0773
import Theorems.hex_fe.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0774
import Theorems.hex_63.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0775

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_s31` (blocks [53295000, 53295500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53295000 <= b) (hhi : b < 53295500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53295260 with h12 | h12
  · rcases Nat.lt_or_ge b 53295140 with h6 | h6
    · rcases Nat.lt_or_ge b 53295080 with h3 | h3
      · rcases Nat.lt_or_ge b 53295040 with h1 | h1
        · rcases Nat.lt_or_ge b 53295020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0751 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0752 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53295060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0753 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0754 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53295120 with h5 | h5
        · rcases Nat.lt_or_ge b 53295100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0755 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0756 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0757 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53295200 with h9 | h9
      · rcases Nat.lt_or_ge b 53295180 with h8 | h8
        · rcases Nat.lt_or_ge b 53295160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0758 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0759 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0760 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53295240 with h11 | h11
        · rcases Nat.lt_or_ge b 53295220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0761 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0762 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0763 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53295380 with h18 | h18
    · rcases Nat.lt_or_ge b 53295320 with h15 | h15
      · rcases Nat.lt_or_ge b 53295300 with h14 | h14
        · rcases Nat.lt_or_ge b 53295280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0764 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0765 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0766 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53295360 with h17 | h17
        · rcases Nat.lt_or_ge b 53295340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0767 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0768 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0769 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53295440 with h21 | h21
      · rcases Nat.lt_or_ge b 53295420 with h20 | h20
        · rcases Nat.lt_or_ge b 53295400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0770 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0771 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0772 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53295480 with h23 | h23
        · rcases Nat.lt_or_ge b 53295460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0773 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0774 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp08_k0775 b hb (by omega) (by omega)
