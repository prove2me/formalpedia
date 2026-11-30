-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.no_false_no
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:51:20.199136+00:00
-- url     : https://prove2.me/submissions/419ec632-922d-4c0e-b5de-d1bc19c58ad6

import Mathlib
set_option autoImplicit false
theorem solution (J : ℕ) (hJ : 0 < J) (z : Fin J → ℤ) (count : ℤ) (hz : ∀ j, count ≤ z j) :
    count ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩) z ∧
      (0 < count → 0 < Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩) z) := by
  have h : count ≤ Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hJ⟩⟩) z :=
    Finset.le_inf' _ _ (fun j _ => hz j)
  exact ⟨h, fun hc => lt_of_lt_of_le hc h⟩
