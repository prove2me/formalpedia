-- Prove2me | solution 1 for SignedLaplacianCore.prism_mod0_mult
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:03:16.571428+00:00
-- url     : https://prove2.me/submissions/87aa2e1f-2229-4ad2-b2cc-2e8fb47212b5

import Definitions.hex_91.hex_f5.Def_SignedLaplacianSNFCore_9N3AT9

open SignedLaplacianCore
theorem solution (r : Nat) (hr : 1 ≤ r) :
    (8 * r - 4) + 2 + 2 = 2 * (4 * r) := by
  first
  | omega
  | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | (repeat (first | exact Nat.dvd_mul_left _ _ | exact Nat.dvd_mul_right _ _ | apply Nat.dvd_trans ?_ (Nat.dvd_mul_right _ _)))
