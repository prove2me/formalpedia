-- Prove2me | solution 1 for Noba2021.Bridges.realExponentBoundFromAtoms
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T14:56:23.607763+00:00
-- url     : https://prove2.me/submissions/300af7da-ed92-433e-8d1b-5539e1175b45

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_fd.hex_88.Thm_Noba2021_Bridges_temporalCharacteristicComponents
import Theorems.hex_1a.hex_d6.Thm_Noba2021_Bridges_characteristicAtomDeficit
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (B : ℝ≥0) (hB : ∀ t : ℝ≥0, P {ω | M.X t ω ≠ 0} ≤ (B:ℝ≥0∞)*(t:ℝ≥0∞)) :
    ∀ ξ : ℝ, (M.σ2:ℝ)*ξ^2/2 + ∫ z, (1-Real.cos (ξ*z)) ∂M.ν ≤ 2*(B:ℝ) := by
  obtain ⟨ψ,hchar,hRe,_⟩ := Noba2021.Bridges.temporalCharacteristicComponents M
  intro ξ
  let c := (ψ ξ).re
  let f (t : ℝ) := 1-Real.exp (t*c)
  have hf : HasDerivAt f (-c) 0 := by
    have hh : HasDerivAt (fun t : ℝ => t*c) c 0 := by simpa using (hasDerivAt_id 0).mul_const c
    simpa [f, Pi.sub_def] using (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hh.exp
  have H (t : ℝ) (ht : 0 < t) : f t/t ≤ 2*(B:ℝ) := by
    let s := t.toNNReal
    have hs : (s:ℝ) = t := Real.coe_toNNReal t ht.le
    let μ := P.map (M.X s)
    have hm : Measurable (M.X s) := (M.adapted s).mono (F.le s) le_rfl
    letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
    have h := Noba2021.Bridges.characteristicAtomDeficit μ ξ
    have hS : μ {z : ℝ | z ≠ 0} = P {ω | M.X s ω ≠ 0} :=
      Measure.map_apply hm (measurableSet_singleton (0:ℝ)).compl
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (hB s)
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,ENNReal.coe_toReal,hs] at hb
    change 1-(charFun (P.map (M.X s)) ξ).re ≤ _ at h
    rw [hchar,Complex.exp_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,hs,hS] at h
    have H₀ := mul_le_mul_of_nonneg_left (Real.cos_le_one (((↑t:ℂ)*ψ ξ).im))
      (Real.exp_pos (t*c)).le
    apply (div_le_iff₀ ht).mpr
    change 1-Real.exp (t*c) ≤ _
    change 1-Real.exp (t*c)*Real.cos (((↑t:ℂ)*ψ ξ).im) ≤ _ at h
    rw [mul_one] at H₀
    linarith
  have hlim : Tendsto (fun t : ℝ => f t/t) (𝓝[>]0) (𝓝 (-c)) := by
    simpa [f,slope,div_eq_mul_inv,mul_comm] using hf.tendsto_slope_zero_right
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), f t/t ≤ 2*(B:ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact H t ht
  rw [← (hRe ξ).2]
  exact le_of_tendsto hlim hsmall
