-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_4
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:40:20.606318+00:00
-- url     : https://prove2.me/submissions/49b252d5-4a61-4778-9995-23d69928b52c

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_0e.hex_30.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999045
import Theorems.hex_7d.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999046
import Theorems.hex_9c.hex_29.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999047
import Theorems.hex_09.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999048
import Theorems.hex_c9.hex_03.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999049

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999045 <= b) (hhi : b < 52999050) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999046
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999045 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999047
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999046 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999048
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999047 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999049
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999048 b hb (by omega) hk3
        ·
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999049 b hb (by omega) (by omega)
