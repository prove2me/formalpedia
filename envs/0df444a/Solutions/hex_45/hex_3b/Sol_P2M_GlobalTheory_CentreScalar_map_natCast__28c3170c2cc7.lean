-- Prove2me | solution 1 for P2M_GlobalTheory_CentreScalar_map_natCast__28c3170c2cc7
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T06:10:30.215242+00:00
-- url     : https://prove2.me/submissions/e278a2e0-9bb3-4e37-97fa-2654ed8acb88

import Mathlib
set_option maxHeartbeats 400000

open scoped InnerProductSpace TensorProduct
open MeasureTheory NumberField IsDedekindDomain
open ValuativeRel IsLocalRing
open Matrix
variable {E : Type} [Field E] [CharZero E] {n : Type} [Fintype n] [DecidableEq n]

theorem solution {R : Type} [CommRing R] (ψ : E →+* R) (N : ℕ) : (N : Matrix n n E).map ψ = N := by
  rw [← Matrix.diagonal_natCast, ← Matrix.diagonal_natCast, Matrix.diagonal_map (map_zero ψ)]
  simp
