-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC1.meshCoeffUniformSmallV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:59:42.217812+00:00
-- url     : https://prove2.me/submissions/c9df178c-f48b-4513-bef6-782096fc3f2c

import Mathlib
set_option autoImplicit false
theorem solution
    (c : Nat → NNReal)
    (h : ∀ ε : Real, 0 < ε → ∃ N, ∀ n, N ≤ n → (c n : Real) < ε)
    (ε : Real) (hε : 0 < ε) :
    ∃ N, ∀ n m, N ≤ n → N ≤ m → (c n : Real) + c m < ε := by
  obtain ⟨N1, h1⟩ := h (ε / 2) (by linarith)
  obtain ⟨N2, h2⟩ := h (ε / 2) (by linarith)
  exact ⟨max N1 N2, fun n m hn hm => by
    have g1 := h1 n (le_trans (le_max_left _ _) hn)
    have g2 := h2 m (le_trans (le_max_right _ _) hm)
    linarith⟩
