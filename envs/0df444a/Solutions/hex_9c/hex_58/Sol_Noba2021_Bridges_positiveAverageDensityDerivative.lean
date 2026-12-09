-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageDensityDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:23:06.165568+00:00
-- url     : https://prove2.me/submissions/dc6ef687-c6da-4702-ae41-a6cd28b1e787

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hf : Continuous f) (hd : DensityOn f d (Ioi 0)) :
    let A (x : ℝ) := (∫ s in ε..2*ε, f (x+s))/ε
    let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
    ∀ x ≥ 0, HasDerivAt A (B x) x := by
  dsimp only
  intro x hx
  have H := (Noba2021.Bridges.positiveIntervalAverageDerivative f ε hf).1 x
  have h₁ : 0 < x+ε := add_pos_of_nonneg_of_pos hx hε
  have h₂ : 0 < x+2*ε := by linarith
  have he : x+ε ≤ x+2*ε := by linarith
  have hD := (hd.2.2 (x+ε) h₁ (x+2*ε) h₂ he).2
  rw [intervalIntegral.integral_comp_add_left,← hD]
  exact H
