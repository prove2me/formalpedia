-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s08
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-17T23:57:38.302487+00:00
-- url     : https://prove2.me/submissions/e0e06c96-89af-4054-8841-aaf3d352fb08

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_41.hex_98.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0176
import Theorems.hex_8e.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0177
import Theorems.hex_73.hex_60.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0178
import Theorems.hex_bb.hex_72.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0179
import Theorems.hex_5a.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0180
import Theorems.hex_6b.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0181
import Theorems.hex_b5.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0182
import Theorems.hex_b6.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0183
import Theorems.hex_94.hex_2b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0184
import Theorems.hex_e3.hex_d6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0185
import Theorems.hex_dd.hex_65.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0186
import Theorems.hex_8a.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0187
import Theorems.hex_8c.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0188
import Theorems.hex_31.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0189
import Theorems.hex_4d.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0190
import Theorems.hex_0a.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0191
import Theorems.hex_92.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0192
import Theorems.hex_82.hex_b6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0193
import Theorems.hex_70.hex_cd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0194
import Theorems.hex_d5.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0195
import Theorems.hex_f8.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0196
import Theorems.hex_57.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0197
import Theorems.hex_50.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0198
import Theorems.hex_fc.hex_f8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0199
import Theorems.hex_08.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_s08` (blocks [52323500, 52324000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52323500 <= b) (hhi : b < 52324000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52323760 with h12 | h12
  · rcases Nat.lt_or_ge b 52323640 with h6 | h6
    · rcases Nat.lt_or_ge b 52323580 with h3 | h3
      · rcases Nat.lt_or_ge b 52323540 with h1 | h1
        · rcases Nat.lt_or_ge b 52323520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0176 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0177 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52323560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0178 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0179 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52323620 with h5 | h5
        · rcases Nat.lt_or_ge b 52323600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0180 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0181 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0182 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52323700 with h9 | h9
      · rcases Nat.lt_or_ge b 52323680 with h8 | h8
        · rcases Nat.lt_or_ge b 52323660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0183 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0184 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0185 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52323740 with h11 | h11
        · rcases Nat.lt_or_ge b 52323720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0186 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0187 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0188 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52323880 with h18 | h18
    · rcases Nat.lt_or_ge b 52323820 with h15 | h15
      · rcases Nat.lt_or_ge b 52323800 with h14 | h14
        · rcases Nat.lt_or_ge b 52323780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0189 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0190 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0191 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52323860 with h17 | h17
        · rcases Nat.lt_or_ge b 52323840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0192 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0193 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0194 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52323940 with h21 | h21
      · rcases Nat.lt_or_ge b 52323920 with h20 | h20
        · rcases Nat.lt_or_ge b 52323900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0195 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0196 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0197 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52323980 with h23 | h23
        · rcases Nat.lt_or_ge b 52323960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0198 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0199 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp09_k0200 b hb (by omega) (by omega)
