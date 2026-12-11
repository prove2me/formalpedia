-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T03:32:23.77147+00:00
-- url     : https://prove2.me/submissions/b3a78c2c-429f-41dc-8314-0d83570e5c5a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_b4.hex_0f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head
import Theorems.hex_93.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_rest

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 200000010 <= b) (hhi : b < 202000000) :
    forall n : Nat,
      Membership.mem ((Finset.Icc (max 4 (b * 1000000))
        (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      (Exists fun p : Nat => And
        (Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p)
        (Exists fun q : Nat => And
          (Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
            (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q)
          (n = p + q))) := by
  rcases Nat.lt_or_ge b 200000050 with h | h
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_head b hb hlo h
  · exact Richstein2001.segmented_sieve_block_witnesses_chunk_4_200_part_1_rest_rest b hb h hhi

