-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_1
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:40:06.214581+00:00
-- url     : https://prove2.me/submissions/1124b02f-a3b1-4ecd-b77c-785781867def

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_e4.hex_a5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999030
import Theorems.hex_24.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999031
import Theorems.hex_ba.hex_a1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999032
import Theorems.hex_cb.hex_24.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999033
import Theorems.hex_f2.hex_5c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999034

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999030 <= b) (hhi : b < 52999035) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999031
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999030 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999032
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999031 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999033
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999032 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999034
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999033 b hb (by omega) hk3
        ·
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999034 b hb (by omega) (by omega)
