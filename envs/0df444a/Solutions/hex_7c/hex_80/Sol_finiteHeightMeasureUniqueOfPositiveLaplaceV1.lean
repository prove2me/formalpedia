-- Prove2me | solution 1 for finiteHeightMeasureUniqueOfPositiveLaplaceV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:29:34.602852+00:00
-- url     : https://prove2.me/submissions/b46ca4b6-86b3-4dd8-9c6c-64abbdfe8592

import Theorems.hex_2a.hex_b4.Thm_Kyprianou_Ch05_bivariateMeasureEqOfLaplaceV1
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x)
    (h : ∀ b : ℝ, 0 < b →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-b*x)) ∂μ) =
      ∫⁻ x, ENNReal.ofReal (Real.exp (-b*x)) ∂ν) : μ = ν := by
  let k : ℝ → ℝ × ℝ := fun x => (0,x)
  have hk : Measurable k := measurable_const.prodMk measurable_id
  let M := μ.map k
  let N := ν.map k
  letI : IsFiniteMeasure M := ⟨by simpa [M,Measure.map_apply hk MeasurableSet.univ] using measure_lt_top μ univ⟩
  letI : IsFiniteMeasure N := ⟨by simpa [N,Measure.map_apply hk MeasurableSet.univ] using measure_lt_top ν univ⟩
  have hm : ∀ᵐ z ∂M, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    have hs : MeasurableSet {z : ℝ × ℝ | 0 ≤ z.1 ∧ 0 ≤ z.2} :=
      (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_const measurable_snd)
    exact (ae_map_iff hk.aemeasurable hs).mpr (hμ.mono (fun x hx => ⟨le_rfl,hx⟩))
  have hL (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂M) =
        ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂N := by
    have hf : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-a*z.1-b*z.2))) := by fun_prop
    change (∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂(μ.map k)) =
      ∫⁻ z, ENNReal.ofReal (Real.exp (-a*z.1-b*z.2)) ∂(ν.map k)
    rw [lintegral_map hf hk, lintegral_map hf hk]
    simpa [k] using h b hb
  have he := Kyprianou.Ch05.bivariateMeasureEqOfLaplaceV1 M N hm hL
  have hMap := congrArg (fun m : Measure (ℝ × ℝ) => m.map Prod.snd) he
  simpa [M,N,Measure.map_map measurable_snd hk, Function.comp_def,k] using hMap
