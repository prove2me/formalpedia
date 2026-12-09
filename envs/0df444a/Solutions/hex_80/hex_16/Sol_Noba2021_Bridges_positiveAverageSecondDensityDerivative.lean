-- Prove2me | solution 1 for Noba2021.Bridges.positiveAverageSecondDensityDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:27:30.978509+00:00
-- url     : https://prove2.me/submissions/0604e3cc-9778-4e3f-b030-bf4950094b0d

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f4.hex_fd.Thm_Noba2021_Bridges_positiveIntervalAverageDerivative
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (w d e : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε) (h : Cline2 w d e) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
    let C (x : ℝ) := (∫ s in ε..2*ε, e (x+s))/ε
    ∀ x ≥ 0, deriv A x=B x ∧ HasDerivAt (deriv A) (C x) x := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
  let B (x : ℝ) := (∫ s in ε..2*ε, d (x+s))/ε
  let C (x : ℝ) := (∫ s in ε..2*ε, e (x+s))/ε
  let d₀ (s : ℝ) := d (max (ε/4) s)
  let B₀ (x : ℝ) := (∫ s in ε..2*ε, d₀ (x+s))/ε
  have hd₀ : Continuous d₀ := h.2.1.comp_continuous
    (continuous_const.max continuous_id) (fun s => show 0 < max (ε/4) s from
      (show 0<ε/4 by positivity).trans_le (le_max_left _ _))
  have hB (x : ℝ) (hx : -(ε/2)<x) : B x=B₀ x := by
    unfold B B₀
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith : ε ≤ 2*ε)] at hs
    change d (x+s)=d (max (ε/4) (x+s))
    rw [max_eq_right (by linarith [hs.1])]
  have hA (x : ℝ) (hx : -(ε/2)<x) : deriv A x=B x := by
    have H := (Noba2021.Bridges.positiveIntervalAverageDerivative w ε h.1.1).1 x
    have hd := (h.1.2.1.2.2 (x+ε) (by linarith : 0<x+ε)
      (x+2*ε) (by linarith : 0<x+2*ε) (by linarith)).2
    unfold B
    rw [intervalIntegral.integral_comp_add_left,← hd]
    exact H.deriv
  intro x hx
  have hxl : -(ε/2)<x := by linarith
  refine ⟨hA x hxl,?_⟩
  have hE := (h.2.2.2.2.2 (x+ε) (by linarith : 0<x+ε)
    (x+2*ε) (by linarith : 0<x+2*ε) (by linarith)).2
  have HD := (Noba2021.Bridges.positiveIntervalAverageDerivative d₀ ε hd₀).1 x
  have hEq : C x=(d₀ (x+2*ε)-d₀ (x+ε))/ε := by
    unfold C d₀
    rw [intervalIntegral.integral_comp_add_left,← hE,max_eq_right (by linarith),max_eq_right (by linarith)]
  change HasDerivAt (deriv A) (C x) x
  rw [hEq]
  apply HD.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hxl] with y hy
  exact (hA y hy).trans (hB y hy)
