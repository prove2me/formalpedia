-- Prove2me | solution 1 for AsymptoticSpectra.thm9_9_log_star_convex
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:08:08.69214+00:00
-- url     : https://prove2.me/submissions/bd7bac95-b7ff-4f58-945c-745520bb7235

import Mathlib
import Definitions.hex_79.hex_b6.Def_AsymptoticSpectra_Defs

set_option autoImplicit false
open AsymptoticSpectra

private noncomputable def model : RectMMSpectrum where
  S := ℕ
  MM := fun _ _ _ => 1
  MonotoneHom := Unit
  eval := fun _ _ => 1
  Xrect := {(1,1,1)}
  spectrum := by ext; simp
  pos := by simp

theorem solution : ¬ (∀ (A : RectMMSpectrum),
    ∀ x ∈ centerTriangle, StarConvex ℝ x (logXrect A)) := by
  intro claim
  have h := claim model (1,1,0) (subset_convexHull ℝ _ (by simp))
  have zero : (0,0,0) ∈ logXrect model := by simp [model, logXrect]
  have bad := h zero (show (0 : ℝ) ≤ 1 by norm_num) le_rfl (by norm_num)
  simp [logXrect, model] at bad
