-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_cumulant_monotone_from_laplace
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T15:22:34.780132+00:00
-- url     : https://prove2.me/submissions/9ce78b6a-f695-4339-a9e8-41140f8a1811

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t q : Time, laplace Y x t q = expNegMass (u t q).toNNReal (x : Mass)) :
    ∀ t : Time, Monotone (u t) := by
  intro t a b hab
  have h : laplace Y 1 t b ≤ laplace Y 1 t a := by
    unfold laplace
    apply lintegral_mono
    intro w
    by_cases hTop : Y.process t w = ⊤
    · simp [expNegMass,hTop]
    · simp only [expNegMass,hTop,if_false]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_right (show (a : ℝ) ≤ (b : ℝ) by exact_mod_cast hab)
        (show 0 ≤ (Y.process t w).toReal from ENNReal.toReal_nonneg)
      linarith
  rw [hL 1 t b, hL 1 t a] at h
  have hOne : ((↑(1 : Time) : Mass).toReal) = 1 := by simp
  simp only [expNegMass, ENNReal.coe_ne_top, if_false, hOne, mul_one,
    Real.coe_toNNReal _ (hu.2 t t.coe_nonneg a).1,
    Real.coe_toNNReal _ (hu.2 t t.coe_nonneg b).1] at h
  have h' := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp h')
