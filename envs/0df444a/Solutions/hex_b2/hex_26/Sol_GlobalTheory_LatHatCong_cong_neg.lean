-- Prove2me | solution 1 for GlobalTheory.LatHatCong.cong_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T22:55:52.805951+00:00
-- url     : https://prove2.me/submissions/5b4635a4-48c2-4ab0-856b-91ed43083af7

import Mathlib
open scoped Matrix
open NumberField

theorem solution {R : Type} [CommRing R] {n : ℕ} {K : Matrix (Fin n) (Fin n) R} {t : R} {M : ℕ} {u y : Fin n → R}
    (e : t • (K *ᵥ u - u) = M • y) : t • (K *ᵥ (-u) - (-u)) = M • (-y) := by
  have : K *ᵥ (-u) - (-u) = -(K *ᵥ u - u) := by rw [Matrix.mulVec_neg]; abel
  rw [this, smul_neg, e, smul_neg]
