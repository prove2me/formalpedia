-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s29
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T15:03:57.15165+00:00
-- url     : https://prove2.me/submissions/5c12c4a4-973b-4591-85df-f3c2d9c38a27

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b3.hex_45.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0701
import Theorems.hex_64.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0702
import Theorems.hex_a4.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0703
import Theorems.hex_4a.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0704
import Theorems.hex_2e.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0705
import Theorems.hex_d6.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0706
import Theorems.hex_5f.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0707
import Theorems.hex_9c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0708
import Theorems.hex_57.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0709
import Theorems.hex_4b.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0710
import Theorems.hex_41.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0711
import Theorems.hex_80.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0712
import Theorems.hex_a7.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0713
import Theorems.hex_ad.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0714
import Theorems.hex_55.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0715
import Theorems.hex_b6.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0716
import Theorems.hex_30.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0717
import Theorems.hex_2f.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0718
import Theorems.hex_2f.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0719
import Theorems.hex_e2.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0720
import Theorems.hex_e1.hex_d2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0721
import Theorems.hex_6a.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0722
import Theorems.hex_dc.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0723
import Theorems.hex_be.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0724
import Theorems.hex_0d.hex_c4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0725

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s29` (blocks [52454000, 52454500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52454000 <= b) (hhi : b < 52454500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52454260 with h12 | h12
  · rcases Nat.lt_or_ge b 52454140 with h6 | h6
    · rcases Nat.lt_or_ge b 52454080 with h3 | h3
      · rcases Nat.lt_or_ge b 52454040 with h1 | h1
        · rcases Nat.lt_or_ge b 52454020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0701 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0702 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52454060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0703 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0704 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52454120 with h5 | h5
        · rcases Nat.lt_or_ge b 52454100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0705 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0706 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0707 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52454200 with h9 | h9
      · rcases Nat.lt_or_ge b 52454180 with h8 | h8
        · rcases Nat.lt_or_ge b 52454160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0708 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0709 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0710 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52454240 with h11 | h11
        · rcases Nat.lt_or_ge b 52454220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0711 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0712 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0713 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52454380 with h18 | h18
    · rcases Nat.lt_or_ge b 52454320 with h15 | h15
      · rcases Nat.lt_or_ge b 52454300 with h14 | h14
        · rcases Nat.lt_or_ge b 52454280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0714 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0715 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0716 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52454360 with h17 | h17
        · rcases Nat.lt_or_ge b 52454340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0717 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0718 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0719 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52454440 with h21 | h21
      · rcases Nat.lt_or_ge b 52454420 with h20 | h20
        · rcases Nat.lt_or_ge b 52454400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0720 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0721 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0722 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52454480 with h23 | h23
        · rcases Nat.lt_or_ge b 52454460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0723 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0724 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0725 b hb (by omega) (by omega)
