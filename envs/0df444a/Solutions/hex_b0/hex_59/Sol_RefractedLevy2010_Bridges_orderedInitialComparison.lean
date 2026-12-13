-- Prove2me | solution 1 for RefractedLevy2010.Bridges.orderedInitialComparison
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:22.289522+00:00
-- url     : https://prove2.me/submissions/0cc39f70-41cb-44a6-a955-827fdbd7864d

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

private theorem correctionBound
    (F u v r : ℝ → ℝ) (hr : Monotone r) (x y δ T ε : ℝ) (hδ : 0 ≤ δ)
    (hT : 0 ≤ T) (hε : 0 ≤ ε) (hxy : x-y+ε ≥ 0)
    (huI : ∀ a b, IntervalIntegrable (fun t => r (u t)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun t => r (v t)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = x+F t - δ * ∫ s in (0 : ℝ)..t, r (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = y+F t - δ * ∫ s in (0 : ℝ)..t, r (v s)) :
    ∀ t ∈ Icc 0 T, u t-v t ≤ x-y+ε := by
  let c : ℝ → ℝ := fun t => δ * ((∫ s in (0 : ℝ)..t, r (v s)) - ∫ s in (0 : ℝ)..t, r (u s))
  have hc : Continuous c := continuous_const.mul
    ((intervalIntegral.continuous_primitive hvI 0).sub (intervalIntegral.continuous_primitive huI 0))
  have hc0 : c 0 = 0 := by simp [c]
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : u t-v t = x-y+c t := by
    rw [hu t ht,hv t ht]
    dsimp [c]
    ring
  have hdec : ∀ m n, 0 ≤ m → m ≤ n → n ≤ T →
      (∀ s ∈ Icc m n, ε ≤ c s) → c n ≤ c m := by
    intro m n hm hmn hn hge
    have hM (s : ℝ) (hs : s ∈ Icc m n) : r (v s) ≤ r (u s) := by
      apply hr
      have HH := hd s ⟨hm.trans hs.1,hs.2.trans hn⟩
      linarith [hge s hs]
    have hI := intervalIntegral.integral_mono_on hmn (hvI m n) (huI m n) hM
    have hV := intervalIntegral.integral_interval_sub_left (hvI 0 n) (hvI 0 m)
    have hU := intervalIntegral.integral_interval_sub_left (huI 0 n) (huI 0 m)
    have hstep := mul_le_mul_of_nonneg_left hI hδ
    rw [← hV,← hU] at hstep
    dsimp [c]
    linarith
  intro t ht
  rw [hd t ht]
  exact add_le_add_right (barrierUpper c hc hc0 T ε hT hε hdec t ht) _

theorem solution
    (F u v r : ℝ → ℝ) (hr : Monotone r) (x y δ T : ℝ) (hδ : 0 ≤ δ) (hT : 0 ≤ T) (hxy : x ≤ y)
    (huI : ∀ a b, IntervalIntegrable (fun t => r (u t)) volume a b)
    (hvI : ∀ a b, IntervalIntegrable (fun t => r (v t)) volume a b)
    (hu : ∀ t ∈ Icc (0 : ℝ) T, u t = x+F t - δ * ∫ s in (0 : ℝ)..t, r (u s))
    (hv : ∀ t ∈ Icc (0 : ℝ) T, v t = y+F t - δ * ∫ s in (0 : ℝ)..t, r (v s)) :
    ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ v t-u t ∧ v t-u t ≤ y-x := by
  intro t ht
  have hlo := correctionBound F u v r hr x y δ T (y-x) hδ hT (sub_nonneg.mpr hxy) (by linarith)
    huI hvI hu hv t ht
  have hhi := correctionBound F v u r hr y x δ T 0 hδ hT le_rfl (by linarith)
    hvI huI hv hu t ht
  exact ⟨by linarith, by linarith⟩
