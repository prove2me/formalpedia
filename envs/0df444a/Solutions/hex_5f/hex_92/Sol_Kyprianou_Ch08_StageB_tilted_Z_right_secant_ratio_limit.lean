-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.tilted_Z_right_secant_ratio_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:53.056288+00:00
-- url     : https://prove2.me/submissions/016c2f9b-9d0f-40a9-afe2-e89944323f62

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
open MeasureTheory Set Filter Kyprianou.Ch08
open scoped Topology

private theorem slope_ratio_right (F W : ℝ → ℝ) (a f w : ℝ)
    (hF : HasDerivWithinAt F f (Ici a) a)
    (hW : HasDerivWithinAt W w (Ici a) a) (hw : w ≠ 0) :
    Tendsto (fun b => (F b - F a) / (W b - W a)) (𝓝[>] a) (𝓝 (f / w)) ∧
      ∀ᶠ b in 𝓝[>] a, W b - W a ≠ 0 := by
  have hs : Ici a \ {a} = Ioi a := by
    ext b
    simp only [Set.mem_sdiff, mem_Ici, mem_singleton_iff, mem_Ioi]
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2),
      fun h => ⟨h.le, h.ne'⟩⟩
  have hFs := hasDerivWithinAt_iff_tendsto_slope.mp hF
  have hWs := hasDerivWithinAt_iff_tendsto_slope.mp hW
  rw [hs] at hFs hWs
  have hnz : ∀ᶠ b in 𝓝[>] a, slope W a b ≠ 0 := hWs.eventually (isOpen_ne.mem_nhds hw)
  refine ⟨(hFs.div hWs hw).congr' ?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin (s := Ioi a), hnz] with b hb hbn
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hb.ne'
    change slope F a b / slope W a b = _
    simp only [slope_def_field, div_div_div_cancel_right₀ hd]
  · filter_upwards [hnz] with b hb
    rw [slope_def_field] at hb
    exact fun h => hb (by rw [h, zero_div])

theorem solution (W : ℝ → ℝ) (a θ p : ℝ) (ha : 0 < a)
    (hW : ContinuousOn W (Ici (0 : ℝ)))
    (hder : derivWithin W (Ici a) a ≠ 0) :
    let V := tiltedScale θ W
    let Z := Zscale p V
    let G := fun y : ℝ => Real.exp (θ * y) * Z y
    Tendsto (fun b => (G b - G a) / (W b - W a)) (𝓝[>] a)
      (𝓝 (Real.exp (θ * a) * (p * V a + θ * Z a) / derivWithin W (Ici a) a)) ∧
      ∀ᶠ b in 𝓝[>] a, W b - W a ≠ 0 := by
  intro V Z G
  have hv : ContinuousOn V (Ici (0 : ℝ)) := by
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hW
  have hvI : ContinuousOn V (Ioi (0 : ℝ)) := hv.mono Ioi_subset_Ici_self
  have hvi : IntervalIntegrable V volume 0 a :=
    (hv.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ha.le
  have hvA : ContinuousAt V a := (hvI a ha).continuousAt (Ioi_mem_nhds ha)
  have hvM := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi hvI a ha
  have hint := intervalIntegral.integral_hasDerivAt_right hvi hvM hvA
  have hZ : HasDerivAt Z (p * V a) a := by
    exact (hint.const_mul p).const_add 1
  have hE : HasDerivAt (fun y : ℝ => Real.exp (θ * y)) (Real.exp (θ * a) * θ) a :=
    (hasDerivAt_const_mul (x := a) θ).exp
  have hG : HasDerivAt G (Real.exp (θ * a) * (p * V a + θ * Z a)) a := by
    convert hE.mul hZ using 1 <;> first | rfl | ring
  have hd : DifferentiableWithinAt ℝ W (Ici a) a := by
    by_contra h
    exact hder (derivWithin_zero_of_not_differentiableWithinAt h)
  exact slope_ratio_right G W a _ _ hG.hasDerivWithinAt hd.hasDerivWithinAt hder
