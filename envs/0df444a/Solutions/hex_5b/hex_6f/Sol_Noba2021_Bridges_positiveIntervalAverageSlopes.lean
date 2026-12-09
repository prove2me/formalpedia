-- Prove2me | solution 1 for Noba2021.Bridges.positiveIntervalAverageSlopes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:24:18.743907+00:00
-- url     : https://prove2.me/submissions/f631e03b-64f6-48f5-be30-863213e86ff6

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_ef.hex_24.Thm_Noba2021_Bridges_controlSlopeConsequences
import Mathlib
open MeasureTheory Set Noba2021
open scoped NNReal
set_option autoImplicit false

theorem solution (w : ℝ → ℝ) (β ε : ℝ) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hw : Slopes w β) :
    let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
    Slopes A β ∧ ∀ x, |A x-w x| ≤ 2*β*ε := by
  dsimp only
  let A (x : ℝ) := (∫ s in ε..2*ε, w (x+s))/ε
  have H := Noba2021.Bridges.controlSlopeConsequences w β hβ hw
  let B : ℝ≥0 := ⟨β,hβ⟩
  have hL : LipschitzWith B w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq,Real.dist_eq]
    change |w x-w y| ≤ β*|x-y|
    exact H.1 x y
  have hC (x : ℝ) : Continuous (fun s => w (x+s)) :=
    hL.continuous.comp (continuous_const.add continuous_id)
  have he : ε ≤ 2*ε := by linarith
  constructor
  · intro x y hxy
    have hu (z : ℝ) : IntervalIntegrable (fun s => w (z+s)) volume ε (2*ε) := (hC z).intervalIntegrable _ _
    have hdiff : A y-A x = (∫ s in ε..2*ε, w (y+s)-w (x+s))/ε := by
      unfold A
      rw [intervalIntegral.integral_sub (hu y) (hu x),sub_div]
    rw [hdiff]
    have h (s : ℝ) : y-x ≤ w (y+s)-w (x+s) ∧ w (y+s)-w (x+s) ≤ β*(y-x) := by
      have Hs := hw (x+s) (y+s) (add_le_add_left hxy s)
      rwa [show y+s-(x+s)=y-x by ring] at Hs
    constructor
    · apply (le_div_iff₀ hε).2
      have hh := intervalIntegral.integral_mono_on he intervalIntegrable_const
        ((hu y).sub (hu x)) (fun s _ => (h s).1)
      simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
      nlinarith
    · apply (div_le_iff₀ hε).2
      have hh := intervalIntegral.integral_mono_on he ((hu y).sub (hu x))
        intervalIntegrable_const (fun s _ => (h s).2)
      simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
      nlinarith
  · intro x
    have hh : A x-w x = (∫ s in ε..2*ε, w (x+s)-w x)/ε := by
      unfold A
      rw [intervalIntegral.integral_sub ((hC x).intervalIntegrable _ _)
        intervalIntegrable_const,sub_div,intervalIntegral.integral_const,smul_eq_mul]
      have h : (2*ε-ε)*w x / ε = w x := by field_simp [hε.ne'] <;> ring
      rw [h]
    rw [hh,abs_div,abs_of_pos hε]
    apply (div_le_iff₀ hε).2
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (C:=2*β*ε) (f := fun s => w (x+s)-w x)
      (a := ε) (b := 2*ε) (fun s hs => by
        rw [uIoc_of_le he] at hs
        rw [Real.norm_eq_abs]
        have h := H.1 (x+s) x
        rw [add_sub_cancel_left,abs_of_nonneg (hε.le.trans hs.1.le)] at h
        exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hs.2 hβ]))
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ 2*ε-ε by linarith)] at hh
    nlinarith
