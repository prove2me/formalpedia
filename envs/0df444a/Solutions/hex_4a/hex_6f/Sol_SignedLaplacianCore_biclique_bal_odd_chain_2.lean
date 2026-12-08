-- Prove2me | solution 2 for SignedLaplacianCore.biclique_bal_odd_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:03:24.344757+00:00
-- url     : https://prove2.me/submissions/2eb7bc0d-8760-4e4b-88fb-16c0a1f3c88a

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore

theorem solution (a : Nat) :
    a ∣ (4 * a * (a - 1) * (a - 1)) := by
  refine ⟨4 * (a - 1) * (a - 1), ?_⟩
  calc
    4 * a * (a - 1) * (a - 1)
        = (a * 4) * (a - 1) * (a - 1) := by rw [Nat.mul_comm 4 a]
    _ = a * (4 * (a - 1) * (a - 1)) := by simp only [Nat.mul_assoc]
