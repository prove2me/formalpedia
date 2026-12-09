-- Prove2me | solution 1 for Noba2021.Bridges.regularLowerExitRightLimits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:06:34.24266+00:00
-- url     : https://prove2.me/submissions/b10c7f27-8e53-4f6e-83c4-d0b796b996db

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
import Theorems.hex_9f.hex_a7.Thm_Noba2021_Bridges_regularUpperExitLeftLimits
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (ha : 0<a)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    Tendsto (phiUp M q a) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (phiDown M q a) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨N,hX,_,_,_,_,_⟩ := Noba2021.Bridges.reflectedNobaModel M
  have he (ω : Ω) : firstAbove N.X 0 ω=firstBelow M.X 0 ω := by
    unfold firstAbove firstBelow
    simp only [hX,neg_pos]
  obtain ⟨hU,hD⟩ := Noba2021.Bridges.regularUpperExitLeftLimits N q a hq ha
    (hDown.mono fun ω h => (he ω).trans h)
  have ht : Tendsto (fun x : ℝ => a-x) (𝓝[>] 0) (𝓝[<] a) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : ContinuousAt (fun x : ℝ => a-x) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    refine ⟨by simpa only [sub_zero] using (hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_lt_self _ (show (0:ℝ)<x from hx)
  have H (x : ℝ) := Noba2021.Bridges.dualExitTransform M N hX q a x
  constructor
  · simpa only [Function.comp_def,fun x => (H x).2] using hD.comp ht
  · simpa only [Function.comp_def,fun x => (H x).1] using hU.comp ht
