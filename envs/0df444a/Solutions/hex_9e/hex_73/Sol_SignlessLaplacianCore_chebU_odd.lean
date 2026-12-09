-- Prove2me | solution 1 for SignlessLaplacianCore.chebU_odd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:19:38.170388+00:00
-- url     : https://prove2.me/submissions/0b77f564-f651-42d1-b807-5de7c8c5178d

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (k : Nat) : chebU k % 2 = 1 := by
  have aux : ∀ k, chebU k ≤ chebU (k + 1) ∧ chebU k % 2 = 1 ∧ chebU (k + 1) % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have e : chebU (k + 1 + 1) = 4 * chebU (k + 1) - chebU k := rfl
      exact ⟨by omega, ih.2.2, by omega⟩
  exact (aux k).2.1
