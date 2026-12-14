-- Prove2me | solution 3 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:49:28.15322+00:00
-- url     : https://prove2.me/submissions/868fe460-f23a-487a-953f-8dc38ca755ad

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_60.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b0
import Theorems.hex_36.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b1
import Theorems.hex_a5.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b2
import Theorems.hex_f6.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b3
import Theorems.hex_b4.hex_b0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b4
import Theorems.hex_48.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b5
import Theorems.hex_33.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b6
import Theorems.hex_9b.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b7
import Theorems.hex_9b.hex_70.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b8
import Theorems.hex_28.hex_ac.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b9

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50010140 <= b) (hhi : b < 50010150) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50010145 : b < 50010145 then
    if h_50010142 : b < 50010142 then
      if h_50010141 : b < 50010141 then
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b0 b hb (by omega) (by omega)
      else
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b1 b hb (by omega) (by omega)
    else
      if h_50010143 : b < 50010143 then
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b2 b hb (by omega) (by omega)
      else
        if h_50010144 : b < 50010144 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b3 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b4 b hb (by omega) (by omega)
  else
    if h_50010147 : b < 50010147 then
      if h_50010146 : b < 50010146 then
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b5 b hb (by omega) (by omega)
      else
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b6 b hb (by omega) (by omega)
    else
      if h_50010148 : b < 50010148 then
        exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b7 b hb (by omega) (by omega)
      else
        if h_50010149 : b < 50010149 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b8 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp01_c0015_b9 b hb (by omega) (by omega)
