-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s14
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T13:41:08.367164+00:00
-- url     : https://prove2.me/submissions/e518fc57-80c4-46a2-bcda-950a4b52363a

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_e0.hex_f6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0326
import Theorems.hex_d7.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0327
import Theorems.hex_96.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0328
import Theorems.hex_a1.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0329
import Theorems.hex_75.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0330
import Theorems.hex_6d.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0331
import Theorems.hex_cf.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0332
import Theorems.hex_ff.hex_8f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0333
import Theorems.hex_7a.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0334
import Theorems.hex_65.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0335
import Theorems.hex_87.hex_f2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0336
import Theorems.hex_be.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0337
import Theorems.hex_83.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0338
import Theorems.hex_ac.hex_ee.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0339
import Theorems.hex_dc.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0340
import Theorems.hex_01.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0341
import Theorems.hex_ab.hex_d7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0342
import Theorems.hex_a6.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0343
import Theorems.hex_20.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0344
import Theorems.hex_b0.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0345
import Theorems.hex_9e.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0346
import Theorems.hex_74.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0347
import Theorems.hex_d2.hex_88.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0348
import Theorems.hex_f3.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0349
import Theorems.hex_b1.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0350

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_s14` (blocks [52846500, 52847000)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52846500 <= b) (hhi : b < 52847000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52846760 with h12 | h12
  · rcases Nat.lt_or_ge b 52846640 with h6 | h6
    · rcases Nat.lt_or_ge b 52846580 with h3 | h3
      · rcases Nat.lt_or_ge b 52846540 with h1 | h1
        · rcases Nat.lt_or_ge b 52846520 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0326 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0327 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52846560 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0328 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0329 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846620 with h5 | h5
        · rcases Nat.lt_or_ge b 52846600 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0330 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0331 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0332 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52846700 with h9 | h9
      · rcases Nat.lt_or_ge b 52846680 with h8 | h8
        · rcases Nat.lt_or_ge b 52846660 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0333 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0334 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0335 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846740 with h11 | h11
        · rcases Nat.lt_or_ge b 52846720 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0336 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0337 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0338 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52846880 with h18 | h18
    · rcases Nat.lt_or_ge b 52846820 with h15 | h15
      · rcases Nat.lt_or_ge b 52846800 with h14 | h14
        · rcases Nat.lt_or_ge b 52846780 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0339 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0340 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0341 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846860 with h17 | h17
        · rcases Nat.lt_or_ge b 52846840 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0342 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0343 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0344 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52846940 with h21 | h21
      · rcases Nat.lt_or_ge b 52846920 with h20 | h20
        · rcases Nat.lt_or_ge b 52846900 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0345 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0346 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0347 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52846980 with h23 | h23
        · rcases Nat.lt_or_ge b 52846960 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0348 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0349 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp22_k0350 b hb (by omega) (by omega)
