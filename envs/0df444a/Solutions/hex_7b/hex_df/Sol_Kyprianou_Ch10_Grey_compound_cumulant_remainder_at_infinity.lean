-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.compound_cumulant_remainder_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T14:17:07.583712+00:00
-- url     : https://prove2.me/submissions/02d257b8-a199-4348-ad71-bb5b13fc213d

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (c rate : ℝ) (hc : 0 < c) (hrate : 0 ≤ rate) (ℓ : ℝ → ℝ)
    (hCont : ContinuousOn ℓ (Ici 0))
    (hℓ : ∀ q : ℝ, 0 ≤ q → 0 ≤ ℓ q ∧ ℓ q ≤ 1)
    (hLim : Tendsto ℓ atTop (nhds 1))
    (hψ : ∀ q : ℝ, 0 ≤ q → Mechanism.psi T q.toNNReal = c*q - rate*ℓ q)
    (t : ℝ) (ht : 0 ≤ t) :
    (∀ θ : Time, (θ : ℝ)*Real.exp (-c*t) ≤ u t θ) ∧
    Tendsto (fun θ : Time => u t θ - (θ : ℝ)*Real.exp (-c*t)) atTop
      (nhds (rate/c * (1-Real.exp (-c*t)))) := by
  let G := fun (θ : Time) (s : ℝ) => Real.exp (c*s) * u s θ
  let d := fun (θ : Time) (s : ℝ) => Real.exp (c*s) * (rate*ℓ (u s θ))
  have hG (θ : Time) : ContinuousOn (G θ) (Ici 0) :=
    (show Continuous (fun s : ℝ => Real.exp (c*s)) by fun_prop).continuousOn.mul
      (fun s hs => (hu.2 s hs θ).2.continuousWithinAt)
  have hD (θ : Time) (s : ℝ) (hs : 0 < s) : HasDerivAt (G θ) (d θ s) s := by
    have h1 : HasDerivAt (fun r : ℝ => c*r) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have H := h1.exp.mul ((hu.2 s hs.le θ).2.hasDerivAt (Ici_mem_nhds hs))
    have hEq : Real.exp (c*s)*c*u s θ + Real.exp (c*s)*(-Mechanism.psi T (u s θ).toNNReal) =
        d θ s := by
      rw [hψ _ (hu.2 s hs.le θ).1]
      dsimp [d]
      ring
    rw [← hEq]
    exact H
  have hI (θ : Time) (s : ℝ) (hs : 0 ≤ s) : IntervalIntegrable (d θ) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs]
    refine (show Continuous (fun r : ℝ => Real.exp (c*r)) by fun_prop).continuousOn.mul
      (continuousOn_const.mul (hCont.comp (fun r hr =>
        ((hu.2 r hr.1 θ).2.continuousWithinAt).mono Icc_subset_Ici_self) ?_))
    exact fun r hr => (hu.2 r hr.1 θ).1
  have hFT (θ : Time) (s : ℝ) (hs : 0 ≤ s) : (∫ r in (0 : ℝ)..s, d θ r) = G θ s - (θ : ℝ) := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs
      ((hG θ).mono Icc_subset_Ici_self) (fun r hr => hD θ r hr.1) (hI θ s hs)
    simpa [G,hu.1] using H
  have hLower (θ : Time) (s : ℝ) (hs : 0 ≤ s) :
      (θ : ℝ)*Real.exp (-c*s) ≤ u s θ := by
    have H : 0 ≤ ∫ r in (0 : ℝ)..s, d θ r :=
      intervalIntegral.integral_nonneg hs (fun r hr =>
        mul_nonneg (Real.exp_pos (c*r)).le (mul_nonneg hrate (hℓ _ (hu.2 r hr.1 θ).1).1))
    rw [hFT θ s hs] at H
    have J := (div_le_iff₀ (Real.exp_pos (c*s))).mpr (by simpa [G,mul_comm] using sub_nonneg.mp H)
    simpa [div_eq_mul_inv,← Real.exp_neg,neg_mul] using J
  refine ⟨fun θ => hLower θ t ht,?_⟩
  have hU (r : ℝ) (hr : 0 ≤ r) : Tendsto (fun θ : Time => u r θ) atTop atTop := by
    have hCast : Tendsto ((↑) : Time → ℝ) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
    exact tendsto_atTop_mono (fun θ => hLower θ r hr) (hCast.atTop_mul_const (Real.exp_pos _))
  have hDL : Tendsto (fun θ : Time => ∫ r in (0 : ℝ)..t, d θ r) atTop
      (nhds (∫ r in (0 : ℝ)..t, Real.exp (c*r)*rate)) := by
    simp only [intervalIntegral.integral_of_le ht]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.exp (c*t)*rate)
    · exact Eventually.of_forall fun θ =>
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hI θ t ht)).aestronglyMeasurable
    · refine Eventually.of_forall fun θ => ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
      have hℓ' := hℓ _ (hu.2 r hr.1.le θ).1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg hrate hℓ'.1))]
      exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hc.le))
        (by simpa using mul_le_mul_of_nonneg_left hℓ'.2 hrate) (mul_nonneg hrate hℓ'.1) (Real.exp_pos _).le
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Ioc (0 : ℝ) t) measurableSet_Ioc] with r hr
      simpa [d,Function.comp_def,mul_assoc] using ((hLim.comp (hU r hr.1.le)).const_mul (Real.exp (c*r)*rate))
  have hE : (∫ r in (0 : ℝ)..t, Real.exp (c*r)*rate) =
      (Real.exp (c*t)-1)*rate/c := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left Real.exp hc.ne',integral_exp]
    simp [smul_eq_mul,div_eq_mul_inv]
    <;> ring
  have hEq (θ : Time) : u t θ - (θ : ℝ)*Real.exp (-c*t) =
      Real.exp (-c*t)*(∫ r in (0 : ℝ)..t, d θ r) := by
    rw [hFT θ t ht]
    dsimp [G]
    rw [mul_sub,← mul_assoc,← Real.exp_add]
    ring_nf
    simp
  simp_rw [hEq]
  have H := hDL.const_mul (Real.exp (-c*t))
  convert H using 2
  rw [hE]
  have hprod : Real.exp (-c*t)*Real.exp (c*t) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  field_simp [hc.ne']
  simp only [neg_mul] at hprod ⊢
  linear_combination rate * (-hprod)
