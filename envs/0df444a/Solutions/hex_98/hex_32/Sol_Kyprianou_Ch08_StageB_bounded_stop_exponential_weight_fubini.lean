-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.bounded_stop_exponential_weight_fubini
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:19:51.656672+00:00
-- url     : https://prove2.me/submissions/4b31ebbc-7fe2-418b-bf3a-d8e21afed2dd

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (T k : ℝ) (hT : 0 ≤ T) (S : Ω → ℝ) (hSm : Measurable S)
    (hS : ∀ ω, S ω ∈ Icc 0 T) (J : Ω → ℝ) (hJ : Integrable J P)
    (M : ℝ → Ω → ℝ)
    (hSet : ∀ s ∈ Ioc (0 : ℝ) T, (∫ w in {w | s < S w}, J w ∂P) =
      ∫ w in {w | s < S w}, M s w ∂P) :
    (∫ w, Real.exp (k * S w) * J w ∂P) =
      (∫ w, J w ∂P) + ∫ s in (0 : ℝ)..T,
        k * Real.exp (k * s) * ∫ w in {w | s < S w}, M s w ∂P := by
  let g := fun s : ℝ => k * Real.exp (k * s)
  let ν := volume.restrict (Ioc 0 T)
  let E := {p : Ω × ℝ | p.2 < S p.1}
  let f := E.indicator (fun p : Ω × ℝ => J p.1 * g p.2)
  have hgm : Continuous g := by fun_prop
  have hgi : Integrable g ν := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hgm.intervalIntegrable 0 T)
  have hE : MeasurableSet E := measurableSet_lt measurable_snd (hSm.comp measurable_fst)
  have hfi : Integrable f (P.prod ν) := (hJ.mul_prod hgi).indicator hE
  have hy (w : Ω) : (∫ s, f (w,s) ∂ν) = Real.exp (k * S w) * J w - J w := by
    have hf : (fun s => f (w,s)) = (Iio (S w)).indicator (fun s => J w * g s) := by
      funext s
      simp [f, E, Set.indicator]
    rw [hf, integral_indicator measurableSet_Iio]
    change (∫ s, J w * g s ∂((volume.restrict (Ioc 0 T)).restrict (Iio (S w)))) = _
    rw [Measure.restrict_restrict measurableSet_Iio]
    have hcut : Iio (S w) ∩ Ioc 0 T = Ioo 0 (S w) := by
      ext s
      constructor
      · rintro ⟨h₁, h₂⟩; exact ⟨h₂.1,h₁⟩
      · rintro ⟨h₁, h₂⟩; exact ⟨h₂,h₁,h₂.le.trans (hS w).2⟩
    rw [hcut, integral_const_mul, ← integral_Icc_eq_integral_Ioo,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hS w).1]
    have hder (s : ℝ) : HasDerivAt (fun s : ℝ => Real.exp (k * s)) (g s) s := by
      have hh := (Real.hasDerivAt_exp (k*s)).comp s ((hasDerivAt_id s).const_mul k)
      simpa [g, mul_comm, Function.comp_def] using hh
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hder s) (hgm.intervalIntegrable 0 (S w))]
    simp only [mul_zero, Real.exp_zero]
    ring
  have hs (s : ℝ) (hsT : s ∈ Ioc (0 : ℝ) T) :
      (∫ w, f (w,s) ∂P) = g s * ∫ w in {w | s < S w}, M s w ∂P := by
    have hf : (fun w => f (w,s)) = {w | s < S w}.indicator (fun w => g s * J w) := by
      funext w
      simp [f, E, Set.indicator, mul_comm]
    rw [hf, integral_indicator (measurableSet_lt measurable_const hSm), integral_const_mul, hSet s hsT]
  have hsplit : (∫ w, Real.exp (k * S w) * J w ∂P) =
      (∫ w, J w ∂P) + ∫ w, (∫ s, f (w,s) ∂ν) ∂P := by
    have hi := hfi.integral_prod_left
    rw [← integral_add hJ hi]
    apply integral_congr_ae
    filter_upwards [] with w
    simp only [hy]
    ring
  rw [hsplit, integral_integral_swap (f := fun w s => f (w,s)) hfi,
    intervalIntegral.integral_of_le hT]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  exact hs
