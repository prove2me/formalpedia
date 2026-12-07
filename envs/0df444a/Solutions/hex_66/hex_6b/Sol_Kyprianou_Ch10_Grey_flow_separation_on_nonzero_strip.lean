-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.flow_separation_on_nonzero_strip
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:17:56.170088+00:00
-- url     : https://prove2.me/submissions/160cba93-f5aa-435a-9873-ac1fba388d45

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

private theorem separate_on_strip (f ψ : ℝ → ℝ) {a b s t : ℝ}
    (hab : a ≤ b) (hst : s ≤ t)
    (hψ : ContinuousOn ψ (Icc a b))
    (hne : ∀ x ∈ Icc a b, ψ x ≠ 0)
    (hstrip : ∀ r ∈ Icc s t, f r ∈ Icc a b)
    (hf : ContinuousOn f (Icc s t))
    (hderiv : ∀ r ∈ Ioo s t, HasDerivAt f (-ψ (f r)) r) :
    (∫ v in f s..f t, (-ψ v)⁻¹) = t - s := by
  let clip := fun v : ℝ => max a (min b v)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclip_mem (v : ℝ) : clip v ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩
  have hclip_eq {v : ℝ} (hv : v ∈ Icc a b) : clip v = v :=
    by simp [clip, min_eq_right hv.2, max_eq_right hv.1]
  let g := fun v : ℝ => (-ψ (clip v))⁻¹
  have hg : Continuous g :=
    (hψ.neg.inv₀ (fun v hv => neg_ne_zero.mpr (hne v hv))).comp_continuous hclip hclip_mem
  let G := fun b : ℝ => ∫ v in a..b, g v
  have hG (v : ℝ) : HasDerivAt G (g v) v :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hcont : ContinuousOn (G ∘ f) (Icc s t) :=
    (HasDerivAt.continuousOn (fun v _ => hG v)).comp hf (mapsTo_univ _ _)
  have hchain (r : ℝ) (hr : r ∈ Ioo s t) : HasDerivAt (G ∘ f) 1 r := by
    have hloc := hstrip r (Ioo_subset_Icc_self hr)
    have h := (hG (f r)).comp r (hderiv r hr)
    change HasDerivAt (G ∘ f) (g (f r) * -ψ (f r)) r at h
    have hh : g (f r) * -ψ (f r) = 1 := by
      simp [g, hclip_eq hloc, hne (f r) hloc]
    exact hh ▸ h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hst hcont hchain (intervalIntegrable_const : IntervalIntegrable (fun _ => (1 : ℝ)) volume s t)
  have htime : t - s = G (f t) - G (f s) := by
    simpa [intervalIntegral.integral_const, smul_eq_mul] using hFTC
  have hdifference : G (f t) - G (f s) = ∫ v in f s..f t, g v :=
    intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [htime, hdifference]
  apply intervalIntegral.integral_congr
  intro v hv
  have hmem := uIcc_subset_Icc (hstrip s ⟨le_rfl,hst⟩) (hstrip t ⟨hst,le_rfl⟩) hv
  simp [g, hclip_eq hmem]

/-- Separate the genuine branching cumulant ODE on any closed positive
strip where the mechanism is continuous and does not vanish. -/
theorem solution
    (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (θ : Time)
    {a b s t : ℝ} (hab : a ≤ b) (hs : 0 ≤ s) (hst : s ≤ t)
    (hψ : ContinuousOn (fun v : ℝ => Mechanism.psi T (Real.toNNReal v)) (Icc a b))
    (hne : ∀ v ∈ Icc a b, Mechanism.psi T (Real.toNNReal v) ≠ 0)
    (hstrip : ∀ r ∈ Icc s t, u r θ ∈ Icc a b) :
    (∫ v in u s θ..u t θ, (-Mechanism.psi T (Real.toNNReal v))⁻¹) = t - s := by
  refine separate_on_strip (fun r => u r θ)
    (fun v => Mechanism.psi T (Real.toNNReal v)) hab hst hψ hne hstrip ?_ ?_
  · intro r hr
    have hr0 := hs.trans hr.1
    exact ((hu.2 r hr0 θ).2.continuousWithinAt).mono (fun _ hx => hs.trans hx.1)
  · intro r hr
    have hr0 := lt_of_le_of_lt hs hr.1
    exact (hu.2 r hr0.le θ).2.hasDerivAt (Ici_mem_nhds hr0)
