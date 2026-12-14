-- Prove2me | solution 2 for ThreeSum.BandWeightedScore.partialScore_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:58.416354+00:00
-- url     : https://prove2.me/submissions/d302a607-40e8-4e3e-a8be-f0730764b09b

import Mathlib
import Definitions.hex_da.hex_9d.Def_Submission_ThreeSum_BandCandidateRows
import Definitions.hex_50.hex_48.Def_Submission_ThreeSum_BandPartition
import Definitions.hex_eb.hex_13.Def_Submission_ThreeSum_LightPrimeChain
import Definitions.hex_a8.hex_a2.Def_Submission_ThreeSum_BandWeightedScore
set_option autoImplicit false
open ThreeSum ThreeSum.BandWeightedScore
open BandCandidateRows Finset
open scoped BigOperators
set_option maxHeartbeats 120000
set_option maxRecDepth 8000
theorem solution (primes : ℕ → ℕ) (s q nA nB nC g : ℕ)
    (A B C : ℕ → ℤ) (rs : List Record) : partialScore primes s q nA nB nC g A B C rs 0=0 := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
