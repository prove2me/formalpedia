-- Prove2me | solution 1 for RefractedLevy2010.Bridges.orderedFeedbackComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:27:44.536172+00:00
-- url     : https://prove2.me/submissions/0c1098cf-9189-4711-8809-0fdd0711d809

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


theorem solution (F u v r s : ℝ → ℝ) (hr : Monotone r) (hrs : ∀ z, r z ≤ s z)
    (δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (huI : ∀ a b, IntervalIntegrable (fun t => r (u t)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun t => s (v t)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = F t - δ * ∫ y in (0 : ℝ)..t, r (u y))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = F t - δ * ∫ y in (0 : ℝ)..t, s (v y)) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  let C : ℝ → ℝ := fun t =>
    δ * ((∫ y in (0 : ℝ)..t, r (u y)) - ∫ y in (0 : ℝ)..t, s (v y))
  have hC : Continuous C := continuous_const.mul
    ((intervalIntegral.continuous_primitive huI 0).sub (intervalIntegral.continuous_primitive hvI 0))
  have hC0 : C 0 = 0 := by simp [C]
  have hVu (t : ℝ) (ht : t ∈ Icc 0 T) : v t-u t = C t := by
    rw [hu t ht,hv t ht]
    dsimp [C]
    ring
  have hdec : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T →
      (∀ y ∈ Icc a b, 0 ≤ C y) → C b ≤ C a := by
    intro a b ha hab hb hge
    have hM : ∀ z ∈ Icc a b, r (u z) ≤ s (v z) := by
      intro z hz
      have hz' : z ∈ Icc 0 T := ⟨ha.trans hz.1,hz.2.trans hb⟩
      have hle : u z ≤ v z := sub_nonneg.mp (by rw [hVu z hz']; exact hge z hz)
      exact (hr hle).trans (hrs _)
    have hI := intervalIntegral.integral_mono_on hab (huI a b) (hvI a b) hM
    have hR := intervalIntegral.integral_interval_sub_left (huI 0 b) (huI 0 a)
    have hS := intervalIntegral.integral_interval_sub_left (hvI 0 b) (hvI 0 a)
    have h := mul_le_mul_of_nonneg_left hI hδ
    rw [← hR,← hS] at h
    dsimp [C]
    linarith
  intro t ht
  exact sub_nonpos.mp ((hVu t ht) ▸ barrierUpper C hC hC0 T 0 hT le_rfl hdec t ht)
