-- Prove2me | solution 2 for GlobalTheory.CompHS.ne_bot_of_notMem
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-10T11:58:21.008727+00:00
-- url     : https://prove2.me/submissions/807b220a-c7fb-41be-9cef-cc706ec6b7e3

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits

theorem solution {Y : Scheme.{0}} {I : Y.IdealSheafData} {y : Y} (h : y ∉ I.support) : I ≠ ⊥ := by
  rintro rfl
  exact h (by simp; trivial)
