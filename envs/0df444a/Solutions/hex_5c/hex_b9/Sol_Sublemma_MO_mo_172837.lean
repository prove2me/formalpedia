-- Prove2me | solution 1 for Sublemma.MO.mo_172837
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T19:30:56.593906+00:00
-- url     : https://prove2.me/submissions/174ed26c-a4c7-480e-ab0e-f5305d73a2b6

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution :
  let perturbedPath (a b d₁ d₂ d₃ : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
    ![![a+d₁, -a, 0], ![-a, a+b+d₂, -b], ![0, -b, b+d₃]]
  ∀ a b d₁ d₂ d₃ : ℚ,
    Matrix.det ((perturbedPath a b d₁ d₂ d₃).submatrix ![1, 2] ![1, 2]) =
      a*b + a*d₃ + b*d₂ + b*d₃ + d₂*d₃ := by
  intro perturbedPath a b d₁ d₂ d₃
  simp [Matrix.det_fin_two, perturbedPath, Matrix.submatrix]
  ring
