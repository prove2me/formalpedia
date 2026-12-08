-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.modelConvolutionContinuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T18:41:24.878491+00:00
-- url     : https://prove2.me/submissions/b395d446-b326-4b04-9cd1-183d49308fe4

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Noba2018.Periodic
open scoped Topology
noncomputable section
set_option autoImplicit false

theorem solution (V f : ℝ → ℝ) (b : ℝ)
    (hV : ContinuousOn V (Ici 0)) (hf : ContinuousOn f (Ici b)) :
    Continuous (Noba2018.Periodic.convolution f V b) := by
  let A := fun y : ℝ => V (max 0 y)
  let B := fun y : ℝ => f (max b y)
  let F := fun x y : ℝ => A y * B (x-y)
  have hA : Continuous A := hV.comp_continuous (continuous_const.max continuous_id)
    (fun y => mem_Ici.mpr (le_max_left 0 y))
  have hB : Continuous B := hf.comp_continuous (continuous_const.max continuous_id)
    (fun y => mem_Ici.mpr (le_max_left b y))
  have hF : Continuous (Function.uncurry F) :=
    (hA.comp continuous_snd).mul (hB.comp (continuous_fst.sub continuous_snd))
  have hBnd : Continuous (fun x : ℝ => max 0 (x-b)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  have hInt : Continuous fun x : ℝ => ∫ y in (0 : ℝ)..(max 0 (x-b)), F x y :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hBnd
  convert hInt using 1
  funext x
  by_cases hx : x ≤ b
  · simp [Noba2018.Periodic.convolution,hx,max_eq_left (sub_nonpos.mpr hx)]
  · have hb : b < x := lt_of_not_ge hx
    rw [Noba2018.Periodic.convolution,if_neg hx,max_eq_right (sub_nonneg.mpr hb.le)]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (sub_nonneg.mpr hb.le)]
    intro y hy
    have hby : b ≤ x-y := by linarith [hy.2]
    simp [F,A,B,max_eq_right hy.1,max_eq_right hby]
