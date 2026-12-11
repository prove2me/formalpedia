-- Prove2me | solution 1 for Loeffen2008.Bridges.shiftedClockCashLiminf
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-11T00:00:28.900987+00:00
-- url     : https://prove2.me/submissions/5defb188-b871-416e-a9a7-b9d262f039bc

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (W : ℝ → ℝ≥0∞) (hW : Continuous W)
    (K : ℝ → ℝ≥0∞) (hK : Measurable K) (α : ℝ≥0∞) (hα : α ≠ ⊤)
    (T : ℝ) (τ : ℝ≥0∞) (h : ℕ → ℝ) (h₀ : Tendsto h atTop (𝓝 0)) :
    let E := fun a : ℝ => {s : ℝ | 0 < s ∧ s ≤ T ∧ ENNReal.ofReal (s+a) < τ}
    (∫⁻ s, K s ∂μ) + α*(∫⁻ s in E 0, W s ∂μ) ≤
      liminf (fun n => (∫⁻ s, K s ∂μ) + α*(∫⁻ s in E (h n), W (s+h n) ∂μ)) atTop := by
  let E := fun a : ℝ => {s : ℝ | 0 < s ∧ s ≤ T ∧ ENNReal.ofReal (s+a) < τ}
  let G := fun a : ℝ => (E a).indicator (fun s => W (s+a))
  let C := fun a s => K s+α*G a s
  have he (a : ℝ) : MeasurableSet (E a) := by
    have H : MeasurableSet {s : ℝ | ENNReal.ofReal (s+a) < τ} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_id.add_const a)) measurable_const
    have hEq : E a = Ioc 0 T ∩ {s : ℝ | ENNReal.ofReal (s+a) < τ} := by
      ext s
      simp only [E,mem_setOf_eq,mem_inter_iff,mem_Ioc,and_assoc]
    rw [hEq]
    exact measurableSet_Ioc.inter H
  have hG (a : ℝ) : Measurable (G a) := (hW.measurable.comp (measurable_id.add_const a)).indicator (he a)
  have hC (a : ℝ) : Measurable (C a) := hK.add (measurable_const.mul (hG a))
  have hl (a : ℝ) :
      (∫⁻ s, C a s ∂μ) = (∫⁻ s, K s ∂μ) + α*(∫⁻ s in E a, W (s+a) ∂μ) := by
    dsimp [C]
    rw [lintegral_add_left hK,lintegral_const_mul _ (hG a)]
    dsimp only [G]
    rw [lintegral_indicator (he a)]
  have hPath (s : ℝ) : C 0 s ≤ liminf (fun n => C (h n) s) atTop := by
    have hPoint : Tendsto (fun n => s+h n) atTop (𝓝 s) := by
      simpa only [add_zero] using tendsto_const_nhds.add h₀
    by_cases H : s ∈ E 0
    · have hlt : ENNReal.ofReal s < τ := by simpa only [add_zero] using H.2.2
      have hLt : ∀ᶠ n in atTop, ENNReal.ofReal (s+h n) < τ :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hPoint) (Iio_mem_nhds hlt)
      have hEt : ∀ᶠ n in atTop, s ∈ E (h n) := by
        filter_upwards [hLt] with n hn
        exact ⟨H.1,H.2.1,hn⟩
      have hGT : Tendsto (fun n => G (h n) s) atTop (𝓝 (W s)) := by
        apply (hW.continuousAt.tendsto.comp hPoint).congr'
        filter_upwards [hEt] with n hn
        simp [G,hn]
      have ht : Tendsto (fun n => C (h n) s) atTop (𝓝 (C 0 s)) := by
        have h1 : Tendsto (fun n => α*G (h n) s) atTop (𝓝 (α*W s)) :=
          (ENNReal.continuous_const_mul hα).continuousAt.tendsto.comp hGT
        have h2 : Tendsto (fun n => K s+α*G (h n) s) atTop (𝓝 (K s+α*W s)) :=
          tendsto_const_nhds.add h1
        simpa only [C,G,indicator_of_mem H,add_zero] using h2
      exact ht.liminf_eq.ge
    · apply le_liminf_of_le (hf := by isBoundedDefault)
      apply Eventually.of_forall
      intro n
      simp only [C,G,indicator_of_notMem H,mul_zero,add_zero]
      exact le_self_add
  have hFat := lintegral_liminf_le (μ := μ) (u := atTop) (fun n => hC (h n))
  have HH := (lintegral_mono hPath).trans hFat
  rw [hl 0] at HH
  simp_rw [hl,add_zero] at HH
  exact HH
