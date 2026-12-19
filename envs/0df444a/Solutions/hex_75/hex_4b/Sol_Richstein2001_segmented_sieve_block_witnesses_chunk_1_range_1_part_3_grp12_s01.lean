-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s01
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-18T13:03:46.542145+00:00
-- url     : https://prove2.me/submissions/a356d696-75ab-402f-9b90-4ca950d25bce

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bb.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0001
import Theorems.hex_4c.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0002
import Theorems.hex_7d.hex_7e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0003
import Theorems.hex_3d.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0004
import Theorems.hex_04.hex_8c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0005
import Theorems.hex_9a.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0006
import Theorems.hex_3d.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0007
import Theorems.hex_42.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0008
import Theorems.hex_48.hex_9b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0009
import Theorems.hex_fd.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0010
import Theorems.hex_54.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0011
import Theorems.hex_f9.hex_af.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0012
import Theorems.hex_62.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0013
import Theorems.hex_65.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0014
import Theorems.hex_e2.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0015
import Theorems.hex_e8.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0016
import Theorems.hex_54.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0017
import Theorems.hex_9f.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0018
import Theorems.hex_7b.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0019
import Theorems.hex_3a.hex_ff.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0020
import Theorems.hex_72.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0021
import Theorems.hex_40.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0022
import Theorems.hex_d3.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0023
import Theorems.hex_e7.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0024
import Theorems.hex_c2.hex_97.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0025

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_s01` (blocks [52440000, 52440500)) to 25 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 52440000 <= b) (hhi : b < 52440500) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 52440260 with h12 | h12
  · rcases Nat.lt_or_ge b 52440140 with h6 | h6
    · rcases Nat.lt_or_ge b 52440080 with h3 | h3
      · rcases Nat.lt_or_ge b 52440040 with h1 | h1
        · rcases Nat.lt_or_ge b 52440020 with h0 | h0
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0001 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0002 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 52440060 with h2 | h2
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0003 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0004 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52440120 with h5 | h5
        · rcases Nat.lt_or_ge b 52440100 with h4 | h4
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0005 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0006 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0007 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52440200 with h9 | h9
      · rcases Nat.lt_or_ge b 52440180 with h8 | h8
        · rcases Nat.lt_or_ge b 52440160 with h7 | h7
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0008 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0009 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_w20_k0010 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52440240 with h11 | h11
        · rcases Nat.lt_or_ge b 52440220 with h10 | h10
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0011 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0012 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0013 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 52440380 with h18 | h18
    · rcases Nat.lt_or_ge b 52440320 with h15 | h15
      · rcases Nat.lt_or_ge b 52440300 with h14 | h14
        · rcases Nat.lt_or_ge b 52440280 with h13 | h13
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0014 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0015 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0016 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52440360 with h17 | h17
        · rcases Nat.lt_or_ge b 52440340 with h16 | h16
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0017 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0018 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0019 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 52440440 with h21 | h21
      · rcases Nat.lt_or_ge b 52440420 with h20 | h20
        · rcases Nat.lt_or_ge b 52440400 with h19 | h19
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0020 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0021 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0022 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 52440480 with h23 | h23
        · rcases Nat.lt_or_ge b 52440460 with h22 | h22
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0023 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0024 b hb (by omega) (by omega)
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_3_grp12_k0025 b hb (by omega) (by omega)
