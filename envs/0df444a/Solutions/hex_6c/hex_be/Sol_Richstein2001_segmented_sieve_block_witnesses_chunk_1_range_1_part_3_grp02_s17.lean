-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s17
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T23:53:07.974282+00:00
-- url     : https://prove2.me/submissions/48203726-ba2d-4d67-8a40-fb7e0057d6b9

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_d5.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0401
import Theorems.hex_a8.hex_3d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0402
import Theorems.hex_b4.hex_07.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0403
import Theorems.hex_31.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0404
import Theorems.hex_34.hex_e8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0405
import Theorems.hex_ce.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0406
import Theorems.hex_f1.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0407
import Theorems.hex_0f.hex_00.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0408
import Theorems.hex_8a.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0409
import Theorems.hex_43.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0410
import Theorems.hex_1a.hex_bf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0411
import Theorems.hex_25.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0412
import Theorems.hex_90.hex_76.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0413
import Theorems.hex_d4.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0414
import Theorems.hex_f9.hex_6e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0415
import Theorems.hex_fe.hex_85.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0416
import Theorems.hex_2d.hex_55.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0417
import Theorems.hex_fc.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0418
import Theorems.hex_e1.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0419
import Theorems.hex_a1.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0420
import Theorems.hex_84.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0421
import Theorems.hex_c1.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0422
import Theorems.hex_8c.hex_c7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0423
import Theorems.hex_ca.hex_7f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0424
import Theorems.hex_96.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0425

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_s17` (blocks [52048000, 52048500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52048000 <= b) (hhi : b < 52048500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52048260 with h12 | h12
  · rcases Nat.lt_or_ge b 52048140 with h6 | h6
    · rcases Nat.lt_or_ge b 52048080 with h3 | h3
      · rcases Nat.lt_or_ge b 52048040 with h1 | h1
        · rcases Nat.lt_or_ge b 52048020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0401 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0402 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52048060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0403 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0404 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52048120 with h5 | h5
        · rcases Nat.lt_or_ge b 52048100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0405 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0406 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0407 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52048200 with h9 | h9
      · rcases Nat.lt_or_ge b 52048180 with h8 | h8
        · rcases Nat.lt_or_ge b 52048160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0408 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0409 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0410 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52048240 with h11 | h11
        · rcases Nat.lt_or_ge b 52048220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0411 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0412 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0413 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52048380 with h18 | h18
    · rcases Nat.lt_or_ge b 52048320 with h15 | h15
      · rcases Nat.lt_or_ge b 52048300 with h14 | h14
        · rcases Nat.lt_or_ge b 52048280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0414 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0415 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0416 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52048360 with h17 | h17
        · rcases Nat.lt_or_ge b 52048340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0417 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0418 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0419 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52048440 with h21 | h21
      · rcases Nat.lt_or_ge b 52048420 with h20 | h20
        · rcases Nat.lt_or_ge b 52048400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0420 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0421 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0422 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52048480 with h23 | h23
        · rcases Nat.lt_or_ge b 52048460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0423 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0424 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp02_k0425 b hb (by omega) (by omega)
