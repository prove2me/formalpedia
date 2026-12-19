-- Prove2me | solution 1 for AsymptoticSpectra.strassen_conjecture_9_8
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T02:04:19.105667+00:00
-- url     : https://prove2.me/submissions/1e206a6f-7caf-4d01-94c7-1d2497e41d99

import Mathlib
import Definitions.hex_79.hex_b6.Def_AsymptoticSpectra_Defs

set_option autoImplicit false
open AsymptoticSpectra

private noncomputable def val (b : Bool) : ℝ := if b then Real.exp 2 else 1

private noncomputable def model : RectMMSpectrum where
  S := ℕ
  MM := fun _ _ _ => 1
  MonotoneHom := Bool
  eval := fun b _ => val b
  Xrect := Set.range fun b => (val b, val b, val b)
  spectrum := by ext; simp
  pos := by
    rintro _ ⟨b, rfl⟩
    cases b <;> simp [val, Real.exp_pos]

private theorem points : logXrect model = {(0,0,0), (2,2,2)} := by
  ext x
  simp [logXrect, model, val]
  exact or_congr eq_comm eq_comm

theorem solution : ¬ (∀ (A : RectMMSpectrum),
    Convex ℝ (logXrect A)) := by
  intro claim
  have h := claim model
  rw [points] at h
  have bad := h (show ((0,0,0) : ℝ × ℝ × ℝ) ∈ {(0,0,0), (2,2,2)} by simp)
    (show ((2,2,2) : ℝ × ℝ × ℝ) ∈ {(0,0,0), (2,2,2)} by simp)
    (show (0 : ℝ) ≤ 1/2 by norm_num) (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
  norm_num [Prod.smul_mk] at bad
