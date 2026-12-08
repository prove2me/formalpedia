-- Prove2me | solution 1 for SignedLaplacianCore.biclique_bal_odd_chain
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:12.490373+00:00
-- url     : https://prove2.me/submissions/4c0f8590-99dc-4279-be4f-4501b33a2ef6

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (a : Nat) :
    a ∣ (4 * a * (a - 1) * (a - 1)) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
