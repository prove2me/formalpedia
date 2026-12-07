-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.cumulant_monotone_in_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:49:20.639482+00:00
-- url     : https://prove2.me/submissions/9e09f701-065a-4a36-8ed2-e9efb4e4770e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (t : Time) : Monotone (u (t : ℝ)) := by
  intro a b hab
  have habr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
  have hLap : laplace Y 1 t b ≤ laplace Y 1 t a := by
    apply lintegral_mono
    intro w
    by_cases htop : Y.process t w = ⊤
    · simp [expNegMass, htop]
    · simp only [expNegMass, htop, if_false]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (mul_le_mul_of_nonneg_right habr ENNReal.toReal_nonneg)
  rw [hL, hL] at hLap
  simp only [ENNReal.coe_one, expNegMass, ENNReal.one_ne_top, if_false, ENNReal.toReal_one,
    mul_one, Real.coe_toNNReal _ (hu.2 (t : ℝ) t.coe_nonneg _).1] at hLap
  exact neg_le_neg_iff.mp (Real.exp_le_exp.mp
    ((ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)).mp hLap))
