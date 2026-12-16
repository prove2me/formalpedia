-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s11
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T03:07:27.225691+00:00
-- url     : https://prove2.me/submissions/af58c17d-16a3-4cff-a4ec-0c3ea21dee09

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_34.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0321
import Theorems.hex_1c.hex_61.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0322
import Theorems.hex_a9.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0323
import Theorems.hex_02.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0324
import Theorems.hex_75.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0325
import Theorems.hex_26.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0326
import Theorems.hex_69.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0327
import Theorems.hex_90.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0328
import Theorems.hex_60.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0329
import Theorems.hex_e7.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0330
import Theorems.hex_6e.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0331
import Theorems.hex_d8.hex_d9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0332
import Theorems.hex_ef.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0333
import Theorems.hex_3a.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0334
import Theorems.hex_90.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0335
import Theorems.hex_bc.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0336
import Theorems.hex_92.hex_1b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0337
import Theorems.hex_0b.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0338
import Theorems.hex_cd.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0339
import Theorems.hex_88.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0340
import Theorems.hex_06.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0341
import Theorems.hex_73.hex_e3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0342
import Theorems.hex_6f.hex_5f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0343
import Theorems.hex_dd.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0344
import Theorems.hex_05.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0345
import Theorems.hex_f1.hex_52.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0346
import Theorems.hex_ff.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0347
import Theorems.hex_85.hex_25.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0348
import Theorems.hex_06.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0349
import Theorems.hex_03.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0350
import Theorems.hex_77.hex_b2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0351
import Theorems.hex_57.hex_b5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0352

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_s11` (blocks [50016620, 50017260)) to 32 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50016620 <= b) (hhi : b < 50017260) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50016940 with h15 | h15
  · rcases Nat.lt_or_ge b 50016780 with h7 | h7
    · rcases Nat.lt_or_ge b 50016700 with h3 | h3
      · rcases Nat.lt_or_ge b 50016660 with h1 | h1
        · rcases Nat.lt_or_ge b 50016640 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0321 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0322 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50016680 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0323 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0324 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50016740 with h5 | h5
        · rcases Nat.lt_or_ge b 50016720 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0325 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0326 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50016760 with h6 | h6
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0327 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0328 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50016860 with h11 | h11
      · rcases Nat.lt_or_ge b 50016820 with h9 | h9
        · rcases Nat.lt_or_ge b 50016800 with h8 | h8
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0329 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0330 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50016840 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0331 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0332 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50016900 with h13 | h13
        · rcases Nat.lt_or_ge b 50016880 with h12 | h12
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0333 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0334 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50016920 with h14 | h14
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0335 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0336 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50017100 with h23 | h23
    · rcases Nat.lt_or_ge b 50017020 with h19 | h19
      · rcases Nat.lt_or_ge b 50016980 with h17 | h17
        · rcases Nat.lt_or_ge b 50016960 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0337 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0338 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50017000 with h18 | h18
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0339 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0340 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50017060 with h21 | h21
        · rcases Nat.lt_or_ge b 50017040 with h20 | h20
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0341 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0342 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50017080 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0343 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0344 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50017180 with h27 | h27
      · rcases Nat.lt_or_ge b 50017140 with h25 | h25
        · rcases Nat.lt_or_ge b 50017120 with h24 | h24
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0345 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0346 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50017160 with h26 | h26
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0347 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0348 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50017220 with h29 | h29
        · rcases Nat.lt_or_ge b 50017200 with h28 | h28
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0349 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0350 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50017240 with h30 | h30
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0351 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_remainder_k0352 b hb (by omega) (by omega)
