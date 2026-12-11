-- Prove2me | solution 1 for GlobalTheory.CplCosetPt.lin_apply_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T18:56:21.286915+00:00
-- url     : https://prove2.me/submissions/23955b42-f96d-4da5-92f3-7c4425b4dbf5

import Mathlib

theorem solution {E : Type} [Field E] [NumberField E] {n : ℕ} (g : (Fin n → E) →ₗ[E] (Fin n → E)) (w : Fin n → E) (l : Fin n) :
    g w l = ∑ k, w k * g (Pi.single k 1) l := by
  conv_lhs => rw [show w = ∑ k, w k • (Pi.single k 1 : Fin n → E) by
    ext i; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum, Finset.sum_apply]
