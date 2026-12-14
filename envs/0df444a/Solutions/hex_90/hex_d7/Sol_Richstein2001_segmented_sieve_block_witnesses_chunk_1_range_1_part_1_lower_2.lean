-- Prove2me | solution 2 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T15:49:31.093677+00:00
-- url     : https://prove2.me/submissions/60a1fdd2-72d3-4a80-8457-2b23e0102a93

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_cb.hex_17.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp01
import Theorems.hex_61.hex_37.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp02
import Theorems.hex_04.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp03
import Theorems.hex_9c.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp04
import Theorems.hex_84.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp05
import Theorems.hex_75.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp06
import Theorems.hex_78.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp07
import Theorems.hex_8c.hex_d3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp08
import Theorems.hex_63.hex_12.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp09
import Theorems.hex_cd.hex_84.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp10
import Theorems.hex_f3.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp11
import Theorems.hex_8d.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp12
import Theorems.hex_68.hex_04.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp13
import Theorems.hex_dc.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp14
import Theorems.hex_d1.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp15
import Theorems.hex_9e.hex_28.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp16
import Theorems.hex_09.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp17
import Theorems.hex_d6.hex_df.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp18
import Theorems.hex_6e.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp19
import Theorems.hex_6b.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp20

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50000000 <= b) (hhi : b < 50010000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  if h_50005000 : b < 50005000 then
    if h_50002500 : b < 50002500 then
      if h_50001000 : b < 50001000 then
        if h_50000500 : b < 50000500 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp01 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp02 b hb (by omega) (by omega)
      else
        if h_50001500 : b < 50001500 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp03 b hb (by omega) (by omega)
        else
          if h_50002000 : b < 50002000 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp04 b hb (by omega) (by omega)
          else
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp05 b hb (by omega) (by omega)
    else
      if h_50003500 : b < 50003500 then
        if h_50003000 : b < 50003000 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp06 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp07 b hb (by omega) (by omega)
      else
        if h_50004000 : b < 50004000 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp08 b hb (by omega) (by omega)
        else
          if h_50004500 : b < 50004500 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp09 b hb (by omega) (by omega)
          else
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp10 b hb (by omega) (by omega)
  else
    if h_50007500 : b < 50007500 then
      if h_50006000 : b < 50006000 then
        if h_50005500 : b < 50005500 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp11 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp12 b hb (by omega) (by omega)
      else
        if h_50006500 : b < 50006500 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp13 b hb (by omega) (by omega)
        else
          if h_50007000 : b < 50007000 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp14 b hb (by omega) (by omega)
          else
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp15 b hb (by omega) (by omega)
    else
      if h_50008500 : b < 50008500 then
        if h_50008000 : b < 50008000 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp16 b hb (by omega) (by omega)
        else
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp17 b hb (by omega) (by omega)
      else
        if h_50009000 : b < 50009000 then
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp18 b hb (by omega) (by omega)
        else
          if h_50009500 : b < 50009500 then
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp19 b hb (by omega) (by omega)
          else
            exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_lower_grp20 b hb (by omega) (by omega)
