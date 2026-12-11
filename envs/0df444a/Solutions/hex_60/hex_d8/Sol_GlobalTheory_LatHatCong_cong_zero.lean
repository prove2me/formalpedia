-- Prove2me | solution 1 for GlobalTheory.LatHatCong.cong_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:33:09.370216+00:00
-- url     : https://prove2.me/submissions/9ffd4af2-ec83-4b0e-a6ff-3a88b79fc17d

import Mathlib
set_option autoImplicit false
open scoped Matrix
theorem solution {R : Type} [CommRing R] {n : ℕ} (K : Matrix (Fin n) (Fin n) R) (t : R) (M : ℕ) :
    t • (K *ᵥ 0 - 0) = M • (0 : Fin n → R) := by
  simp
