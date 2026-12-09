-- Prove2me | solution 1 for Noba2021.Bridges.weakLimitPositiveFirstMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:40:00.349772+00:00
-- url     : https://prove2.me/submissions/ff00ae2e-de30-4ee6-b592-deb6ddb93243

import Theorems.hex_b2.hex_17.Thm_Noba2021_Bridges_weakLimitPositiveSecondMoment
import Theorems.hex_49.hex_38.Thm_Noba2021_Bridges_uniformSquareTruncationError
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution (μ : ProbabilityMeasure ℝ) (ν : ℕ → ProbabilityMeasure ℝ)
    (hν : Tendsto ν atTop (𝓝 μ)) (f : ℝ → ℝ) (hf : Continuous f) (hn : ∀ x, 0≤f x)
    (B : ℝ≥0∞) (hB : B<⊤)
    (h : ∀ i, ∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ν i:Measure ℝ) ≤ B) :
    Tendsto (fun n => ∫ x,f x ∂(ν n : Measure ℝ)) atTop (𝓝 (∫ x,f x ∂(μ:Measure ℝ))) := by
  obtain ⟨hb,hI,hIn⟩ := Noba2021.Bridges.weakLimitPositiveSecondMoment μ ν hν f hf hn B hB h
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M := 1+4*B.toReal/ε
  have hM : 0<M := by unfold M; positivity
  have hs : B.toReal/M < ε/4 := by
    apply (div_lt_iff₀ hM).mpr
    have H : ε/4*M=B.toReal+ε/4 := by
      unfold M
      field_simp [hε.ne']
      <;> ring
    rw [H]
    linarith
  let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨fun x => min (f x) M,hf.min continuous_const⟩
      M (fun x y => by
        change |min (f x) M-min (f y) M|≤M
        rw [abs_le]
        have hl (z : ℝ) : 0 ≤ min (f z) M := le_min (hn _) hM.le
        have hu (z : ℝ) : min (f z) M ≤ M := min_le_right ..
        exact ⟨by linarith [hl x,hu y],by linarith [hl y,hu x]⟩)
  have he (ρ : ProbabilityMeasure ℝ) (hF : Integrable f (ρ:Measure ℝ))
      (hR : (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂(ρ:Measure ℝ))≤B) :
      |(∫ x, f x ∂(ρ:Measure ℝ))-(∫ x,g x ∂(ρ:Measure ℝ))|<ε/4 :=
    (Noba2021.Bridges.uniformSquareTruncationError (ρ:Measure ℝ) f hf.measurable hn hF B hB hR M hM).trans_lt hs
  have H := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν) g
  filter_upwards [(Metric.tendsto_nhds.mp H) (ε/4) (by linarith)] with n hn'
  rw [Real.dist_eq] at hn' ⊢
  let a := ∫ x,f x ∂(ν n:Measure ℝ)
  let b := ∫ x,g x ∂(ν n:Measure ℝ)
  let c := ∫ x,g x ∂(μ:Measure ℝ)
  let d := ∫ x,f x ∂(μ:Measure ℝ)
  change |a-d|<ε
  have h1 : |a-b|<ε/4 := he (ν n) (hIn n) (h n)
  have h2 : |b-c|<ε/4 := hn'
  have h3 : |c-d|<ε/4 := by rw [abs_sub_comm]; exact he μ hI hb
  have h := (abs_sub_le a b d).trans (add_le_add_right (abs_sub_le b c d) _)
  linarith
