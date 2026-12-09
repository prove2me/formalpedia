-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.killedTimeIntegralExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:53:12.681881+00:00
-- url     : https://prove2.me/submissions/700d7e22-8955-46a3-b0fc-0333957e6e9f

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Order.MonotoneConvergence

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

open scoped Classical in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (M : Measure ℝ≥0) (A : ℕ → Ω → ℝ≥0∞)
    (hA : ∀ n, Measurable (A n))
    (hm : ∀ w, Monotone (fun n => A n w))
    (hc : ∀ w (t : ℝ≥0), ∃ n, (t:ℝ≥0∞) < A n w)
    (g : ℝ≥0 × Ω → ℝ≥0∞) (hg : Measurable g)
    (d : ℝ≥0 → ℝ≥0∞) (hd : Measurable d) :
    Tendsto (fun n => ∫⁻ t, d t *
      (∫⁻ w, if (t:ℝ≥0∞) < A n w then g (t,w) else 0 ∂P) ∂M) atTop
      (𝓝 (∫⁻ t, d t * (∫⁻ w, g (t,w) ∂P) ∂M)) := by
  classical
  let f (n : ℕ) (z : ℝ≥0 × Ω) := if (z.1:ℝ≥0∞) < A n z.2 then d z.1 * g z else 0
  have hf (n : ℕ) : Measurable (f n) := Measurable.ite
    (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) ((hA n).comp measurable_snd))
    ((hd.comp measurable_fst).mul hg) measurable_const
  have hmf : Monotone f := by
    intro i j hij z
    by_cases h : (z.1:ℝ≥0∞) < A i z.2
    · simp [f,h,h.trans_le (hm z.2 hij)]
    · simp [f,h]
  have hsup (z : ℝ≥0 × Ω) : (⨆ n, f n z) = d z.1*g z := by
    apply le_antisymm
    · exact iSup_le (fun n => by unfold f; split <;> simp)
    · obtain ⟨n,hn⟩ := hc z.2 z.1
      exact le_iSup_of_le n (by simp [f,hn])
  have hK := tendsto_atTop_iSup (fun i j hij => lintegral_mono (hmf hij) :
    Monotone (fun n => ∫⁻ z, f n z ∂M.prod P))
  rw [← lintegral_iSup hf hmf] at hK
  simp_rw [hsup] at hK
  have he (n : ℕ) : (∫⁻ z, f n z ∂M.prod P) = ∫⁻ t, d t *
      (∫⁻ w, if (t:ℝ≥0∞) < A n w then g (t,w) else 0 ∂P) ∂M := by
    rw [lintegral_prod _ (hf n).aemeasurable]
    apply lintegral_congr
    intro t
    have hi : Measurable (fun w => if (t:ℝ≥0∞) < A n w then g (t,w) else 0) := Measurable.ite
      (measurableSet_lt measurable_const (hA n))
      (hg.comp (measurable_const.prodMk measurable_id)) measurable_const
    rw [← lintegral_const_mul _ hi]
    apply lintegral_congr
    intro w
    by_cases h : (t:ℝ≥0∞) < A n w <;> simp [f,h]
  simp_rw [he] at hK
  have H : (∫⁻ z, d z.1*g z ∂M.prod P) = ∫⁻ t, d t*(∫⁻ w,g (t,w) ∂P) ∂M := by
    have Hm : Measurable (fun z : ℝ≥0 × Ω => d z.1 * g z) := (hd.comp measurable_fst).mul hg
    rw [lintegral_prod _ Hm.aemeasurable]
    apply lintegral_congr
    intro t
    exact lintegral_const_mul (μ := P) (d t) (show Measurable (fun w : Ω => g (t,w)) from hg.comp (measurable_const.prodMk measurable_id))
  simpa only [H] using hK
