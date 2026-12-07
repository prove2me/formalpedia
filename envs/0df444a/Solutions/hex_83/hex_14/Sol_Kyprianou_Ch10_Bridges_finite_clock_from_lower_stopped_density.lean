-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.finite_clock_from_lower_stopped_density
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:48:56.697897+00:00
-- url     : https://prove2.me/submissions/c629a222-a9fc-450a-8531-89af8cd8e319

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

open MeasureTheory Filter Set
open scoped ENNReal
set_option autoImplicit false

theorem solution    {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω) [IsProbabilityMeasure Q]
    (D : Ω → ℝ≥0∞) (hMass : (∫⁻ w, D w ∂P) = 1)
    (S : ℕ → Set Ω) (hSm : ∀ n, MeasurableSet (S n)) (hSo : Monotone S)
    (hZero : ∀ᵐ w ∂P.restrict (⋃ n, S n)ᶜ, D w = 0)
    (hSlice : ∀ n, (∫⁻ w in S n, D w ∂P) ≤ Q (S n)) :
    ∀ᵐ w ∂Q, w ∈ ⋃ n, S n := by
  let E := ⋃ n, S n
  have hE : MeasurableSet E := MeasurableSet.iUnion hSm
  have hEq := lintegral_add_compl (μ := P) D hE
  rw [lintegral_congr_ae hZero, lintegral_zero, add_zero, hMass] at hEq
  have hBound : (P.withDensity D) E ≤ Q E := by
    change (P.withDensity D) (⋃ n, S n) ≤ Q (⋃ n, S n)
    rw [hSo.measure_iUnion, hSo.measure_iUnion]
    exact iSup_mono fun n => by
      rw [withDensity_apply D (hSm n)]
      exact hSlice n
  rw [withDensity_apply D hE, hEq] at hBound
  rw [ae_iff]
  change Q Eᶜ = 0
  rw [measure_compl hE (measure_ne_top _ _), measure_univ]
  exact tsub_eq_zero_of_le hBound
