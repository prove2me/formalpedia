-- Prove2me | solution 1 for SignlessLaplacianCore.turan_Q_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-09T09:17:46.705876+00:00
-- url     : https://prove2.me/submissions/de7f9041-6d70-400b-83d9-2ed603028da2

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore
theorem solution (n m : Nat) (hn : 3 ≤ n) (hm : 2 ≤ m) :
    (n - 1) + 1 + n * (m - 2) + 1 + (n - 2) + 1 = n * m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_add]
  omega
