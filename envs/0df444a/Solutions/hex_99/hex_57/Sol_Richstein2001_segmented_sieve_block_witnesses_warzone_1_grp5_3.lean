-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_warzone_1_grp5_3
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-16T15:40:15.516327+00:00
-- url     : https://prove2.me/submissions/34ad8c79-be83-4724-8cdc-61b7739b0934

import Mathlib
import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Theorems.hex_35.hex_ea.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999040
import Theorems.hex_fd.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999041
import Theorems.hex_ba.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999042
import Theorems.hex_d0.hex_c0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999043
import Theorems.hex_a5.hex_80.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999044

set_option maxRecDepth 200000
set_option maxHeartbeats 20000000

open scoped BigOperators Classical

theorem solution
    (b : Nat) (hb : b < 400000001)
    (hlo : 52999040 <= b) (hhi : b < 52999045) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  by_cases hk0 : b < 52999041
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999040 b hb (by omega) hk0
  ·
    by_cases hk1 : b < 52999042
    · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999041 b hb (by omega) hk1
    ·
      by_cases hk2 : b < 52999043
      · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999042 b hb (by omega) hk2
      ·
        by_cases hk3 : b < 52999044
        · exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999043 b hb (by omega) hk3
        ·
          exact Richstein2001.segmented_sieve_block_witnesses_chunk_3_part_1_lower_b52999044 b hb (by omega) (by omega)
