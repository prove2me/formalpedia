-- Prove2me | solution 1 for Noba2018.Periodic.bernsteinCompensatedTransform
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T19:41:14.546581+00:00
-- url     : https://prove2.me/submissions/d962438e-a6c0-42e5-823d-5e5ae855d233

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
import Theorems.hex_38.hex_c3.Thm_Noba2018_Periodic_compensatedKernelPos
import Theorems.hex_40.hex_76.Thm_Noba2018_Periodic_realPickKernelTransform

open Noba2018.Periodic

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option autoImplicit false

/-- Tonelli for the nonnegative compensated Lévy divided difference: turns
the Bernstein mixture into an integrable rational kernel, without interchanging
separately nonintegrable truncated Lévy terms. -/
theorem solution (η : Measure ℝ) [SFinite η] (hη : ∀ᵐ t ∂η, 0 < t)
    (π : ℝ → ℝ) (hπ : ∀ j > 0, 0 ≤ π j)
    (hI : ∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η)
    (hRep : ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η)
    (a s : ℝ) (ha : 0 < a) (hs : 0 < s) (hsa : s ≠ a) :
    let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
    let ρ (t : ℝ) := s/(t*(s+t)*(a+t))
    IntegrableOn (fun j => K j*π j) (Ioi 0) →
      Integrable ρ η ∧ (∫ j in Ioi (0 : ℝ), K j*π j) = ∫ t, ρ t ∂η := by
  let K (j : ℝ) := (Real.exp (-s*j)-Real.exp (-a*j))/(s-a)+(1-Real.exp (-a*j))/a
  let ρ (t : ℝ) := s/(t*(s+t)*(a+t))
  let ν := (volume : Measure ℝ).restrict (Ioi (0 : ℝ))
  let F (j t : ℝ) := ENNReal.ofReal (K j*Real.exp (-j*t))
  change Integrable (fun j => K j*π j) ν → Integrable ρ η ∧ (∫ j, K j*π j ∂ν) = ∫ t, ρ t ∂η
  intro hπK
  have hν : ∀ᵐ j ∂ν, 0 < j := ae_restrict_mem measurableSet_Ioi
  have hK (j : ℝ) (hj : 0 < j) : 0 ≤ K j := compensatedKernelPos a s j ha hs hsa hj.le
  have hρ (t : ℝ) (ht : 0 < t) : 0 < ρ t :=
    div_pos hs (mul_pos (mul_pos ht (add_pos hs ht)) (add_pos ha ht))
  have hf : Measurable (Function.uncurry F) := by
    apply ENNReal.measurable_ofReal.comp
    have H : Continuous (fun p : ℝ × ℝ => K p.1*Real.exp (-p.1*p.2)) := by unfold K; fun_prop
    exact H.measurable
  have hleft : (∫⁻ j, ∫⁻ t, F j t ∂η ∂ν) = ENNReal.ofReal (∫ j, K j*π j ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hπK (hν.mono fun j hj => mul_nonneg (hK j hj) (hπ j hj))]
    apply lintegral_congr_ae
    filter_upwards [hν] with j hj
    rw [← ofReal_integral_eq_lintegral_ofReal ((hI j hj).const_mul (K j))
      (Eventually.of_forall fun t => mul_nonneg (hK j hj) (Real.exp_pos _).le),
      integral_const_mul, ← hRep j hj]
  have hright : (∫⁻ t, ∫⁻ j, F j t ∂ν ∂η) = ∫⁻ t, ENNReal.ofReal (ρ t) ∂η := by
    apply lintegral_congr_ae
    filter_upwards [hη] with t ht
    have he : (∫ j, K j*Real.exp (-j*t) ∂ν) = ρ t := by
      have hQ : (∫ j, Real.exp (-t*j)*K j ∂ν) = ρ t :=
        realPickKernelTransform a s t ha hs ht hsa
      rw [← hQ]
      apply integral_congr_ae
      exact Eventually.of_forall fun j => by
        change K j*Real.exp (-j*t) = Real.exp (-t*j)*K j
        rw [show -j*t = -t*j by ring, mul_comm]
    have hi : Integrable (fun j => K j*Real.exp (-j*t)) ν := by
      by_contra hn
      rw [integral_undef hn] at he
      exact (hρ t ht).ne' he.symm
    rw [← he, ofReal_integral_eq_lintegral_ofReal hi
      (hν.mono fun j hj => mul_nonneg (hK j hj) (Real.exp_pos _).le)]
  have hmass : (∫⁻ t, ENNReal.ofReal (ρ t) ∂η) = ENNReal.ofReal (∫ j, K j*π j ∂ν) := by
    rw [← hright, ← lintegral_lintegral_swap hf.aemeasurable, hleft]
  have hrn : 0 ≤ᵐ[η] ρ := hη.mono fun t ht => (hρ t ht).le
  have hρI : Integrable ρ η := by
    have hrm : Measurable ρ := by unfold ρ; fun_prop
    exact ⟨hrm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hrn).2 (by rw [hmass]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hρI,?_⟩
  have hA := integral_nonneg_of_ae (hν.mono fun j hj => mul_nonneg (hK j hj) (hπ j hj))
  have hB := integral_nonneg_of_ae hrn
  rw [← ofReal_integral_eq_lintegral_ofReal hρI hrn] at hmass
  exact (ENNReal.ofReal_eq_ofReal_iff hB hA).mp hmass |>.symm

