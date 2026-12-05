-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.causalConvolutionRightSlopeAtOriginV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T10:47:16.762714+00:00
-- url     : https://prove2.me/submissions/8914bc8f-a97e-409c-bb71-395a29736c01

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Filter Set Topology

/-- The first-order term at the origin of a causal convolution of right-continuous scales. -/
theorem solution (f g : ℝ → ℝ)
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hmf : MonotoneOn f (Ici 0)) (hmg : MonotoneOn g (Ici 0))
    (hf0 : 0 ≤ f 0) (hg0 : 0 ≤ g 0) :
    Tendsto (fun x : ℝ => (∫ s in Ioc 0 x, f s * g (x - s)) / x)
      (𝓝[>] (0 : ℝ)) (𝓝 (f 0 * g 0)) := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have hb (x : ℝ) (hx : 0 < x) :
      f 0 * g 0 ≤ (∫ s in Ioc 0 x, f s * g (x - s)) / x ∧
      (∫ s in Ioc 0 x, f s * g (x - s)) / x ≤ f x * g x := by
    have hI : Set.Icc (0 : ℝ) x ⊆ Ici 0 := fun _ hs => hs.1
    have hsub : MapsTo (fun s : ℝ => x - s) (Icc 0 x) (Ici 0) :=
      fun _ hs => sub_nonneg.mpr hs.2
    have hc : ContinuousOn (fun s : ℝ => f s * g (x - s)) (Icc 0 x) :=
      (hf.mono hI).mul (hg.comp (continuous_const.sub continuous_id).continuousOn hsub)
    have hi : IntervalIntegrable (fun s : ℝ => f s * g (x - s)) volume 0 x := hc.intervalIntegrable_of_Icc hx.le
    have hl (s : ℝ) (hs : s ∈ Icc 0 x) : f 0 * g 0 ≤ f s * g (x - s) := by
      have hfs := hmf (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hs.1 hs.1
      have hgs := hmg (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) (hsub hs) (hsub hs)
      exact mul_le_mul hfs hgs hg0 (hf0.trans hfs)
    have hu (s : ℝ) (hs : s ∈ Icc 0 x) : f s * g (x - s) ≤ f x * g x := by
      have hfx := hmf hs.1 hx.le hs.2
      have hgx := hmg (hsub hs) hx.le (sub_le_self _ hs.1)
      have hfs := hmf (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) hs.1 hs.1
      have hgs := hmg (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0)) (hsub hs) (hsub hs)
      exact mul_le_mul hfx hgx (hg0.trans hgs) (hf0.trans (hfs.trans hfx))
    have low := intervalIntegral.integral_mono_on hx.le
      (intervalIntegrable_const (c := f 0 * g 0)) hi hl
    have high := intervalIntegral.integral_mono_on hx.le hi
      (intervalIntegrable_const (c := f x * g x)) hu
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le hx.le] at low
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_of_le hx.le] at high
    exact ⟨(le_div_iff₀ hx).2 (by simpa [mul_comm] using low),
      (div_le_iff₀ hx).2 (by simpa [mul_comm] using high)⟩
  have hfg : Tendsto (fun x => f x * g x) (𝓝[>] (0 : ℝ)) (𝓝 (f 0 * g 0)) :=
    ((hf 0 (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0))).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).mul
      ((hg 0 (show (0 : ℝ) ∈ Ici 0 from (le_rfl : (0 : ℝ) ≤ 0))).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfg
    (hpos.mono fun x hx => (hb x hx).1) (hpos.mono fun x hx => (hb x hx).2)
