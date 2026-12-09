-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageDerivativeCommutes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:27:53.75997+00:00
-- url     : https://prove2.me/submissions/9caabac1-a034-41f5-ad4c-7b387e041fce

import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (ε : ℝ) (h : ContDiff ℝ 1 f) :
    let A (g : ℝ → ℝ) (x : ℝ) := (∫ s in ε..2*ε, g (x+s))/ε
    deriv (A f) = A (deriv f) := by
  dsimp only
  funext x
  have H := ((Noba2021.Bridges.positiveIntervalAverageDerivative f ε h.continuous).1 x).deriv
  rw [H,intervalIntegral.integral_comp_add_left]
  congr 1
  symm
  have hd : Continuous (deriv f) := (contDiff_one_iff_deriv.mp h).2
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => (h.differentiable (by norm_num) z).hasDerivAt) (hd.intervalIntegrable _ _)
