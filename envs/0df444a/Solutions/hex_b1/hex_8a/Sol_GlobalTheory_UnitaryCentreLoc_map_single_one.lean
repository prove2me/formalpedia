-- Prove2me | solution 1 for GlobalTheory.UnitaryCentreLoc.map_single_one
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:19:26.067985+00:00
-- url     : https://prove2.me/submissions/f6c7bc28-1fb8-40a1-ad93-8e9abdc9aefa

import Mathlib
set_option maxHeartbeats 400000

open scoped InnerProductSpace TensorProduct
open MeasureTheory NumberField IsDedekindDomain
open ValuativeRel IsLocalRing
noncomputable section
open Matrix
variable {E R' : Type} [Field E] [CharZero E] [CommRing R'] {n : Type} [Fintype n] [DecidableEq n]
  (σ : E →+* E) (J : Matrix n n E) (φ : E →+* R') (Z : Matrix n n R')

theorem solution (i j : n) : (Matrix.single i j (1 : E)).map φ = Matrix.single i j 1 := by
  first
  | (aesop; done)
  | (simp; done)
  | omega
  | (norm_num; done)
  | positivity
  | decide
