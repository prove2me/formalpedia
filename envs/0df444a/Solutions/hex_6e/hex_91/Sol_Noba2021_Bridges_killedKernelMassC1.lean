-- Prove2me | solution 1 for Noba2021.Bridges.killedKernelMassC1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:40:56.201487+00:00
-- url     : https://prove2.me/submissions/274eac16-7ada-42ac-9fbc-23feccc27084

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (a : ℝ) (ha : 0<a) (W : ℝ → ℝ)
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hc : Continuous W)
    (h0 : ∀ x≤0, W x=0) :
    ContDiffOn ℝ 1
      (fun x => ∫ y in Ioo (0:ℝ) a, W x*W (a-y)/W a-W (x-y) ∂volume) (Ioo 0 a) := by
  let V (x : ℝ) := ∫ y in (0:ℝ)..x,W y
  have hD (x : ℝ) : HasDerivAt V (W x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hV : ContDiff ℝ 1 V := contDiff_one_iff_deriv.mpr
    ⟨fun x => (hD x).differentiableAt,by simpa only [funext fun x => (hD x).deriv] using hc⟩
  let B := (∫ y in Ioo (0:ℝ) a,W (a-y) ∂volume)/W a
  have hB : ContDiffOn ℝ 1 (fun _ : ℝ => B) (Ioo 0 a) := contDiffOn_const
  have hWV := (hW.mono (show Ioo (0:ℝ) a ⊆ Ioi 0 from fun _ hx => hx.1)).mul hB
  apply (hWV.sub hV.contDiffOn).congr
  intro x hx
  have hI (u : ℝ) : IntegrableOn (fun y => W (u-y)) (Ioo (0:ℝ) a) volume :=
    (hc.comp (continuous_const.sub continuous_id)).integrableOn_Icc (μ:=(volume : Measure ℝ)) |>.mono_set Ioo_subset_Icc_self
  have hE : (∫ y in Ioo (0:ℝ) a,W (x-y) ∂volume)=V x := by
    rw [setIntegral_congr_set (Ioo_ae_eq_Ioc (μ:=(volume : Measure ℝ))),← intervalIntegral.integral_of_le ha.le,intervalIntegral.integral_comp_sub_left]
    have hZ : (∫ y in x-a..0,W y)=0 := by
      rw [intervalIntegral.integral_of_le (by linarith [hx.2] : x-a≤0)]
      apply setIntegral_eq_zero_of_forall_eq_zero (μ:=(volume : Measure ℝ))
      exact fun _ h => h0 _ h.2
    have H := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ:=(volume : Measure ℝ)) (x-a) 0) (hc.intervalIntegrable (μ:=(volume : Measure ℝ)) 0 x)
    change (∫ y in x-a..x-0,W y)=V x
    rw [sub_zero,← H,hZ,zero_add]
  have hE' (y : ℝ) : W x*W (a-y)/W a=(W x/W a)*W (a-y) := by ring
  simp_rw [hE']
  rw [integral_sub ((hI a).const_mul _) (hI x),integral_const_mul,hE]
  unfold B
  ring
