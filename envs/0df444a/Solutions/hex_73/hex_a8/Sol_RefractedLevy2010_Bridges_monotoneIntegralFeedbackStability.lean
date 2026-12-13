-- Prove2me | solution 1 for RefractedLevy2010.Bridges.monotoneIntegralFeedbackStability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T09:57:35.343515+00:00
-- url     : https://prove2.me/submissions/79aa601d-f3fe-4eb1-a9e3-725e84ad5d13

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set

private theorem barrierUpper (c : ℝ → ℝ) (hc : Continuous c) (hc0 : c 0 = 0)
    (T ε : ℝ) (_hT : 0 ≤ T) (hε : 0 ≤ ε)
    (hdec : ∀ r t, 0 ≤ r → r ≤ t → t ≤ T →
      (∀ s ∈ Icc r t, ε ≤ c s) → c t ≤ c r) :
    ∀ t ∈ Icc (0 : ℝ) T, c t ≤ ε := by
  intro t ht
  by_contra! hb
  have hh : ε ∈ Icc (c 0) (c t) := ⟨by simpa only [hc0] using hε, hb.le⟩
  obtain ⟨r₀, hr₀, her₀⟩ := intermediate_value_Icc ht.1 hc.continuousOn hh
  let E : Set ℝ := Icc (0 : ℝ) t ∩ c ⁻¹' {ε}
  have hcompact : IsCompact E :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hc)
  obtain ⟨r, hr⟩ :=
    hcompact.exists_isGreatest ⟨r₀, hr₀, her₀⟩
  have hrange : r ∈ Icc (0 : ℝ) t := hr.1.1
  have hcr : c r = ε := hr.1.2
  have hge : ∀ s ∈ Icc r t, ε ≤ c s := by
    intro s hs
    by_contra! hcs
    obtain ⟨v, hv, hcv⟩ :=
      intermediate_value_Icc hs.2 hc.continuousOn (show ε ∈ Icc (c s) (c t)
        from ⟨hcs.le, hb.le⟩)
    have hvr : v ≤ r := hr.2 ⟨⟨hrange.1.trans (hs.1.trans hv.1), hv.2⟩, hcv⟩
    have heq : s = r := le_antisymm (hv.1.trans hvr) hs.1
    exact hcs.ne (by simpa only [heq] using hcr)
  have hd := hdec r t hrange.1 hrange.2 ht.2 hge
  exact hb.not_ge (by simpa only [hcr] using hd)

private theorem upperBound
    (f g u v rate : ℝ → ℝ) (hRate : Monotone rate)
    (δ T ε : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (huI : ∀ a b, IntervalIntegrable (fun s => rate (u s)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun s => rate (v s)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = f t - δ * ∫ s in (0 : ℝ)..t, rate (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = g t - δ * ∫ s in (0 : ℝ)..t, rate (v s))
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, |f t - g t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, u t - v t ≤ 2 * ε := by
  let c : ℝ → ℝ := fun t =>
    δ * ((∫ s in (0 : ℝ)..t, rate (v s)) - ∫ s in (0 : ℝ)..t, rate (u s))
  have hc : Continuous c := continuous_const.mul
    ((intervalIntegral.continuous_primitive hvI 0).sub
      (intervalIntegral.continuous_primitive huI 0))
  have hc0 : c 0 = 0 := by simp [c]
  have hdiff : ∀ t ∈ Icc (0 : ℝ) T, u t - v t = f t - g t + c t := by
    intro t ht
    rw [hu t ht, hv t ht]
    dsimp [c]
    ring
  have hdec : ∀ r t, 0 ≤ r → r ≤ t → t ≤ T →
      (∀ s ∈ Icc r t, ε ≤ c s) → c t ≤ c r := by
    intro r t hr hrt ht hge
    have hmono : ∀ s ∈ Icc r t, rate (v s) ≤ rate (u s) := by
      intro s hs
      have hst : s ∈ Icc (0 : ℝ) T := ⟨hr.trans hs.1, hs.2.trans ht⟩
      have hs' := (abs_le.mp (hfg s hst)).1
      have hd := hdiff s hst
      have hg := hge s hs
      apply hRate
      linarith
    have hI := intervalIntegral.integral_mono_on hrt (hvI r t) (huI r t) hmono
    have hV := intervalIntegral.integral_interval_sub_left (hvI 0 t) (hvI 0 r)
    have hU := intervalIntegral.integral_interval_sub_left (huI 0 t) (huI 0 r)
    have hstep := mul_le_mul_of_nonneg_left hI hδ
    rw [← hV, ← hU] at hstep
    dsimp [c]
    linarith
  intro t ht
  have hct := barrierUpper c hc hc0 T ε hT hε hdec t ht
  rw [hdiff t ht]
  linarith [(abs_le.mp (hfg t ht)).2]

theorem solution
    (f g u v rate : ℝ → ℝ) (hRate : Monotone rate)
    (δ T ε : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hε : 0 ≤ ε)
    (huI : ∀ a b, IntervalIntegrable (fun s => rate (u s)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun s => rate (v s)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = f t - δ * ∫ s in (0 : ℝ)..t, rate (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = g t - δ * ∫ s in (0 : ℝ)..t, rate (v s))
    (hfg : ∀ t ∈ Icc (0 : ℝ) T, |f t - g t| ≤ ε) :
    ∀ t ∈ Icc (0 : ℝ) T, |u t - v t| ≤ 2 * ε := by
  intro t ht
  have h₁ := upperBound f g u v rate hRate δ T ε hδ hT hε huI hvI hu hv hfg t ht
  have h₂ := upperBound g f v u rate hRate δ T ε hδ hT hε hvI huI hv hu
    (fun s hs => by rw [abs_sub_comm]; exact hfg s hs) t ht
  exact abs_le.mpr ⟨by linarith, h₁⟩
