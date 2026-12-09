-- Prove2me | solution 1 for Noba2021.Bridges.finiteCashRealToEReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:14:37.934637+00:00
-- url     : https://prove2.me/submissions/77a43c13-0bbf-41d4-bb31-4cf0f8b17696

import Mathlib
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution (L R : ℝ≥0∞) (β T w : ℝ)
    (hL : L < ⊤) (hR : R < ⊤) (h : L.toReal-β*R.toReal+T ≤ w) :
    (L:EReal)-(β:EReal)*(R:EReal)+(T:EReal) ≤ (w:EReal) := by
  have H : ((L.toReal-β*R.toReal+T : ℝ):EReal) ≤ (w:EReal) := EReal.coe_le_coe_iff.mpr h
  rw [EReal.coe_add,EReal.coe_sub,EReal.coe_mul,EReal.coe_ennreal_toReal hL.ne,
    EReal.coe_ennreal_toReal hR.ne] at H
  exact H
