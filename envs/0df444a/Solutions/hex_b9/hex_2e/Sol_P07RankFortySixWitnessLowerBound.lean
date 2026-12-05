-- Prove2me | solution 1 for P07RankFortySixWitnessLowerBound
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-05T16:27:08.695212+00:00
-- url     : https://prove2.me/submissions/d70edb93-118d-4155-a758-26c4ad8b30a5

import Definitions.hex_7d.hex_cb.Def_P07Effective8Rank46
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace P07MaxWitness

theorem lower_rank : 46 ≤ M.rank := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N := M.submatrix rows reps
  have htri : N.IsLowerTriangular := by decide
  have hdiag : ∀ i, N.diag i ≠ 0 := by decide
  have hdet : N.det ≠ 0 := by
    simpa [Matrix.det_of_isLowerTriangular N htri, Finset.prod_ne_zero_iff] using hdiag
  have hn : N.rank = 46 := by simpa using Matrix.rank_of_det_ne_zero hdet
  have hm := Matrix.rank_submatrix_le M rows reps
  change N.rank ≤ M.rank at hm
  rwa [hn] at hm

end P07MaxWitness

theorem solution : 46 ≤ P07MaxWitness.M.rank := P07MaxWitness.lower_rank

#print axioms solution
