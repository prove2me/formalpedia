-- Prove2me | solution 3 for ThreeSum.WeightedScore.remaining_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:49:21.135697+00:00
-- url     : https://prove2.me/submissions/21ad63be-3ceb-4fb7-9022-fab24ca24c24

import Definitions.hex_55.hex_fc.Def_Submission_ThreeSum_WeightedModuli
import Definitions.hex_e5.hex_be.Def_Submission_ThreeSum_ModuloCounts
import Definitions.hex_e4.hex_e4.Def_Submission_ThreeSum_WeightedScore
set_option autoImplicit false
open ThreeSum ThreeSum.WeightedScore
open Finset Arithmetic ModuloCounts WeightedModuli
open scoped BigOperators
theorem solution (primes : ℕ → ℕ) (s q nA nB nC : ℕ)
    (a b c : ℕ → ℤ) :
    remaining primes s q nA nB nC a b c 0 = s * count q nA nB nC a b c := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold remaining; try unfold primes; try unfold count; first | rfl | simp_all | ring | omega | grind | aesop)
