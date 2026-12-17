-- Prove2me | solution 2 for GlobalTheory.WtCont.continuous_det_units
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:58:23.360637+00:00
-- url     : https://prove2.me/submissions/b0b7ff5f-1673-47ab-afb9-22fbb46c44c4

import Mathlib

set_option autoImplicit false
open scoped Topology
noncomputable section
open MvPolynomial

theorem solution (n : ℕ) : Continuous (Matrix.GeneralLinearGroup.det : GL (Fin n) ℂ → ℂˣ) := by
  exact Matrix.GeneralLinearGroup.continuous_det
