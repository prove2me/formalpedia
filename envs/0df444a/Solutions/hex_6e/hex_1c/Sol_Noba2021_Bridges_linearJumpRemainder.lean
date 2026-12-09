-- Prove2me | solution 1 for Noba2021.Bridges.linearJumpRemainder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:28:03.522351+00:00
-- url     : https://prove2.me/submissions/f46e075e-7720-4217-9f19-c24803d60a96

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_d6.hex_89.Thm_Noba2021_Bridges_localDensityIncrementBound
import Mathlib.Tactic
open MeasureTheory Set Noba2021
set_option autoImplicit false

theorem solution (f d : ℝ → ℝ) (hf : Cline1 f d) (x : ℝ) (hx : 0 < x) :
    ∃ r C : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 ≤ C ∧
      ∀ z, |z| < r → |jumpIntegrand f d x z| ≤ C * |z| := by
  obtain ⟨ε,C,hε,hC,hLip⟩ :=
    Noba2021.Bridges.localDensityIncrementBound f d hf.2.1 x hx
  let r := min 1 ε
  have hr : 0 < r := lt_min zero_lt_one hε
  refine ⟨r,C+|d x|,hr,min_le_left _ _,by positivity,?_⟩
  intro z hz
  have hn := (abs_lt.mp (hz.trans_le (min_le_right 1 ε))).1
  have hp := (abs_lt.mp (hz.trans_le (min_le_right 1 ε))).2
  have hx' : x ∈ Ioo (x-ε) (x+ε) := ⟨by linarith, by linarith⟩
  have hz' : x+z ∈ Ioo (x-ε) (x+ε) := ⟨by linarith, by linarith⟩
  have hb : |f (x+z)-f x| ≤ C*|z| := by
    simpa only [add_sub_cancel_left] using hLip x (x+z) hx' hz'
  rw [jumpIntegrand,if_pos (hz.trans_le (min_le_left 1 ε))]
  calc
    _ ≤ |f (x+z)-f x| + |d x*z| := abs_sub _ _
    _ ≤ C*|z| + |d x| * |z| := by rw [abs_mul]; exact add_le_add hb le_rfl
    _ = _ := by ring
