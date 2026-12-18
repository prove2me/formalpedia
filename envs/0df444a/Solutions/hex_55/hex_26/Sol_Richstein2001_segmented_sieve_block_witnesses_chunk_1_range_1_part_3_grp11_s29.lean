-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s29
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T02:36:38.509323+00:00
-- url     : https://prove2.me/submissions/15127669-21d3-4bd2-97d9-47849e36a28b

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e6.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0701
import Theorems.hex_62.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0702
import Theorems.hex_d0.hex_68.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0703
import Theorems.hex_d6.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0704
import Theorems.hex_05.hex_db.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0705
import Theorems.hex_93.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0706
import Theorems.hex_18.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0707
import Theorems.hex_f3.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0708
import Theorems.hex_0f.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0709
import Theorems.hex_65.hex_32.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0710
import Theorems.hex_27.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0711
import Theorems.hex_ac.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0712
import Theorems.hex_65.hex_9f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0713
import Theorems.hex_01.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0714
import Theorems.hex_44.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0715
import Theorems.hex_0d.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0716
import Theorems.hex_39.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0717
import Theorems.hex_94.hex_0c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0718
import Theorems.hex_f5.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0719
import Theorems.hex_5b.hex_c2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0720
import Theorems.hex_10.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0721
import Theorems.hex_ac.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0722
import Theorems.hex_68.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0723
import Theorems.hex_43.hex_f4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0724
import Theorems.hex_91.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0725

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_s29` (blocks [52414000, 52414500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52414000 <= b) (hhi : b < 52414500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52414260 with h12 | h12
  · rcases Nat.lt_or_ge b 52414140 with h6 | h6
    · rcases Nat.lt_or_ge b 52414080 with h3 | h3
      · rcases Nat.lt_or_ge b 52414040 with h1 | h1
        · rcases Nat.lt_or_ge b 52414020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0701 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0702 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52414060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0703 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0704 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52414120 with h5 | h5
        · rcases Nat.lt_or_ge b 52414100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0705 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0706 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0707 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52414200 with h9 | h9
      · rcases Nat.lt_or_ge b 52414180 with h8 | h8
        · rcases Nat.lt_or_ge b 52414160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0708 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0709 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0710 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52414240 with h11 | h11
        · rcases Nat.lt_or_ge b 52414220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0711 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0712 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0713 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52414380 with h18 | h18
    · rcases Nat.lt_or_ge b 52414320 with h15 | h15
      · rcases Nat.lt_or_ge b 52414300 with h14 | h14
        · rcases Nat.lt_or_ge b 52414280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0714 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0715 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0716 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52414360 with h17 | h17
        · rcases Nat.lt_or_ge b 52414340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0717 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0718 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0719 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52414440 with h21 | h21
      · rcases Nat.lt_or_ge b 52414420 with h20 | h20
        · rcases Nat.lt_or_ge b 52414400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0720 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0721 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0722 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52414480 with h23 | h23
        · rcases Nat.lt_or_ge b 52414460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0723 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0724 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp11_k0725 b hb (by omega) (by omega)
