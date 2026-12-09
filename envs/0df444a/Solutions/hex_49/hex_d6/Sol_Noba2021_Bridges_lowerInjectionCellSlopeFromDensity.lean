-- Prove2me | solution 1 for Noba2021.Bridges.lowerInjectionCellSlopeFromDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:44.774475+00:00
-- url     : https://prove2.me/submissions/665bb87d-85ef-49f0-b8ec-8e5eeaafd02b

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (w d : ℝ → ℝ) (β : ℝ)
    (hI : ∀ x y, IntervalIntegrable d volume x y)
    (hP : ∀ x y, x≤y → w y-w x=∫ z in x..y, d z)
    (hd : Tendsto d (𝓝 (0:ℝ)) (𝓝 β))
    (y r : ℕ → ℝ) (hY : Tendsto y atTop (𝓝 0)) (hR : Tendsto r atTop (𝓝 0))
    (hR₀ : ∀ᶠ n in atTop, 0<r n) :
    Tendsto (fun n => (w (y n)-w (y n-r n))/r n) atTop (𝓝 β) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : {z : ℝ | |d z-β|<ε/2} ∈ 𝓝 0 := by
    have H := (Metric.tendsto_nhds.mp hd) (ε/2) (by linarith)
    exact H.mono (fun z hz => by simpa only [Real.dist_eq] using hz)
  obtain ⟨δ,hδ,hBound⟩ := Metric.mem_nhds_iff.mp he
  have H := (Metric.tendsto_nhds.mp hY) δ hδ
  have H' := (Metric.tendsto_nhds.mp (by simpa only [sub_zero] using hY.sub hR)) δ hδ
  filter_upwards [hR₀,H,H'] with n hn hy hz
  let x := y n-r n
  let t := y n
  have hxt : x≤t := by unfold x t; linarith
  have H₀ (s : ℝ) (hs : s∈Icc x t) : |d s-β|≤ε/2 := by
    have hball : s∈Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
      rw [Real.dist_eq,sub_zero,abs_lt] at hy hz
      exact ⟨hz.1.trans_le hs.1,hs.2.trans_lt hy.2⟩
    exact (hBound hball).le
  have hE := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε/2) (a:=x) (b:=t) (f:=fun s => d s-β) (fun s hs => by
      rw [uIoc_of_le hxt] at hs
      simpa only [Real.norm_eq_abs] using H₀ s ⟨hs.1.le,hs.2⟩)
  have heq : t-x=r n := by unfold t x; ring
  rw [intervalIntegral.integral_sub (hI _ _) intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul,← hP _ _ hxt,heq,Real.norm_eq_abs,abs_of_pos hn] at hE
  rw [Real.dist_eq]
  change |(w t-w x)/r n-β|<ε
  rw [show (w t-w x)/r n-β=(w t-w x-r n*β)/r n by field_simp [hn.ne'],
    abs_div,abs_of_pos hn]
  have HH : |w t-w x-r n*β|/(r n) ≤ ε/2 := by
    apply (div_le_iff₀ hn).mpr
    simpa only [mul_comm] using hE
  exact HH.trans_lt (by linarith)
