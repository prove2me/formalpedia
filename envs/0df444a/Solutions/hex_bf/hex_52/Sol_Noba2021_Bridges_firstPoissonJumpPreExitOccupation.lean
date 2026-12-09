-- Prove2me | solution 1 for Noba2021.Bridges.firstPoissonJumpPreExitOccupation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:42:56.445037+00:00
-- url     : https://prove2.me/submissions/65db554e-68c0-4a00-a946-f04a8aef9ada

import Theorems.hex_e9.hex_ed.Thm_Noba2021_Bridges_exponentialClockPreExitKernel
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (q r : ℝ) (hr : 0<r) (hq : 0≤q)
    (S : Ω → Set ℝ) (hS : ∀ ω, MeasurableSet (S ω))
    (H : Ω → ℝ → ℝ → ℝ) (hH : ∀ ω s z, H ω s z∈Icc (0:ℝ) 1)
    (hm : Measurable (fun p : Ω × (ℝ × ℝ) =>
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1)) :
    (∫ p : Ω × (ℝ × ℝ),
      (S p.1 ∩ Ici 0).indicator (fun s => Real.exp (-q*s)*H p.1 s p.2.2) p.2.1
          ∂(P.prod ((expMeasure r).prod μ))) =
      r*(∫ ω, ∫ s in Ici (0:ℝ)∩S ω,
        Real.exp (-(q+r)*s)*(∫ z,H ω s z ∂μ) ∂(volume : Measure ℝ) ∂P) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  let f (ω : Ω) (s z : ℝ) := (S ω ∩ Ici 0).indicator (fun t => Real.exp (-q*t)*H ω t z) s
  have hb (ω : Ω) (s z : ℝ) : 0≤f ω s z ∧ ‖f ω s z‖≤1 := by
    by_cases h : s∈S ω∩Ici 0
    · have hNon : 0≤Real.exp (-q*s)*H ω s z := mul_nonneg (Real.exp_pos _).le (hH _ _ _).1
      have hEx : Real.exp (-q*s)≤1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) h.2)
      unfold f
      rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg hNon]
      exact ⟨hNon,mul_le_one₀ hEx (hH _ _ _).1 (hH _ _ _).2⟩
    · simp [f,h]
  have hI : Integrable (fun p : Ω × (ℝ × ℝ) => f p.1 p.2.1 p.2.2)
      (P.prod ((expMeasure r).prod μ)) := Integrable.of_bound hm.aestronglyMeasurable 1
        (Eventually.of_forall (fun p => (hb p.1 p.2.1 p.2.2).2))
  have hLocal (ω : Ω) : Integrable (fun p : ℝ × ℝ => f ω p.1 p.2) ((expMeasure r).prod μ) := by
    have hme : Measurable (fun p : ℝ × ℝ => f ω p.1 p.2) :=
      hm.comp (measurable_const.prodMk measurable_id)
    exact Integrable.of_bound hme.aestronglyMeasurable 1
      (Eventually.of_forall (fun p => (hb ω p.1 p.2).2))
  change (∫ p : Ω × (ℝ × ℝ), f p.1 p.2.1 p.2.2 ∂(P.prod ((expMeasure r).prod μ)))=_
  rw [integral_prod _ hI,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun ω => ?_
  change (∫ p : ℝ × ℝ, f ω p.1 p.2 ∂(expMeasure r).prod μ) = _
  rw [integral_prod _ (hLocal ω)]
  have he (s : ℝ) :
      (∫ z, f ω s z ∂μ)=(S ω∩Ici 0).indicator
        (fun t => Real.exp (-q*t)*(∫ z,H ω t z ∂μ)) s := by
    by_cases h : s∈S ω∩Ici 0
    · simp only [f,indicator_of_mem h,integral_const_mul]
    · simp [f,h]
  simp_rw [he]
  have HH := Noba2021.Bridges.exponentialClockPreExitKernel (fun s => ∫ z,H ω s z ∂μ)
    q r hr (S ω∩Ici 0) ((hS ω).inter measurableSet_Ici)
  have heS : Ici (0:ℝ)∩(S ω∩Ici 0)=Ici 0∩S ω := by ext s; simp [and_comm, and_left_comm]
  rwa [heS] at HH
