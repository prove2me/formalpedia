-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T04:26:26.587822+00:00
-- url     : https://prove2.me/submissions/2d9a908a-6e35-4cd7-9dcc-c43f538825a6

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_16.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_a
import Theorems.hex_a2.hex_d4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_b
import Theorems.hex_98.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_c

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 200000010 <= b) (hhi : b < 200000050) :
    forall n : Nat,
      Membership.mem ((Finset.Icc (max 4 (b * 1000000))
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      (Exists fun p : Nat => And
        (Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p)
        (Exists fun q : Nat => And
          (Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
            (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q)
          (n = p + q))) := by
  rcases Nat.lt_or_ge b 200000024 with h1 | h1
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_a b hb hlo h1
  rcases Nat.lt_or_ge b 200000037 with h2 | h2
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_b b hb h1 h2
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head_c b hb h2 hhi
