-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s08
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T23:46:59.339765+00:00
-- url     : https://prove2.me/submissions/e110ff7e-63db-4b33-a287-03d264fde9d4

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_6d.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0176
import Theorems.hex_9c.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0177
import Theorems.hex_d2.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0178
import Theorems.hex_cf.hex_a3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0179
import Theorems.hex_38.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0180
import Theorems.hex_f0.hex_08.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0181
import Theorems.hex_e5.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0182
import Theorems.hex_9c.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0183
import Theorems.hex_66.hex_44.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0184
import Theorems.hex_ad.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0185
import Theorems.hex_bd.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0186
import Theorems.hex_00.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0187
import Theorems.hex_0f.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0188
import Theorems.hex_9e.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0189
import Theorems.hex_f8.hex_4d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0190
import Theorems.hex_0f.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0191
import Theorems.hex_2d.hex_ce.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0192
import Theorems.hex_68.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0193
import Theorems.hex_59.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0194
import Theorems.hex_4e.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0195
import Theorems.hex_3b.hex_a4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0196
import Theorems.hex_53.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0197
import Theorems.hex_33.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0198
import Theorems.hex_0c.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0199
import Theorems.hex_d9.hex_22.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_s08` (blocks [53083500, 53084000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 53083500 <= b) (hhi : b < 53084000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 53083760 with h12 | h12
  · rcases Nat.lt_or_ge b 53083640 with h6 | h6
    · rcases Nat.lt_or_ge b 53083580 with h3 | h3
      · rcases Nat.lt_or_ge b 53083540 with h1 | h1
        · rcases Nat.lt_or_ge b 53083520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0176 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0177 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 53083560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0178 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0179 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53083620 with h5 | h5
        · rcases Nat.lt_or_ge b 53083600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0180 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0181 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0182 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53083700 with h9 | h9
      · rcases Nat.lt_or_ge b 53083680 with h8 | h8
        · rcases Nat.lt_or_ge b 53083660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0183 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0184 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0185 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53083740 with h11 | h11
        · rcases Nat.lt_or_ge b 53083720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0186 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0187 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0188 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 53083880 with h18 | h18
    · rcases Nat.lt_or_ge b 53083820 with h15 | h15
      · rcases Nat.lt_or_ge b 53083800 with h14 | h14
        · rcases Nat.lt_or_ge b 53083780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0189 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0190 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0191 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53083860 with h17 | h17
        · rcases Nat.lt_or_ge b 53083840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0192 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0193 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0194 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 53083940 with h21 | h21
      · rcases Nat.lt_or_ge b 53083920 with h20 | h20
        · rcases Nat.lt_or_ge b 53083900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0195 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0196 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0197 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 53083980 with h23 | h23
        · rcases Nat.lt_or_ge b 53083960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0198 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0199 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_4_grp03_k0200 b hb (by omega) (by omega)
