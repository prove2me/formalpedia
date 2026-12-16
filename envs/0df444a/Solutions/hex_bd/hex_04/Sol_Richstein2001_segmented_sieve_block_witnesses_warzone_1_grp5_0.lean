-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_0
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:40:00.872265+00:00
-- url     : https://prove2.me/submissions/58fbeef0-5c55-41cc-a41d-cc830b86f8d1

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_63.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999025
import Theorems.hex_77.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999026
import Theorems.hex_1e.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999027
import Theorems.hex_0e.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999028
import Theorems.hex_fc.hex_5e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999029

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999025 <= b) (hhi : b < 52999030) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999026
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999025 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999027
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999026 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999028
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999027 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999029
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999028 b hb (by omega) hk3
        ·
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999029 b hb (by omega) (by omega)
