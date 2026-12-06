-- Prove2me | solution 1 for Kyprianou.Ch09.Games.strictExpJensenV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T01:22:25.870312+00:00
-- url     : https://prove2.me/submissions/36708f59-b104-4ef4-8fb0-bf4f4f3d487d

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
open MeasureTheory Set Filter

/-- Strict Jensen for the exponential, using its tangent and the fact
that a nonconstant real random variable misses the tangency point
on a set of positive probability. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hi : Integrable X P)
    (he : Integrable (fun w => Real.exp (X w)) P)
    (hNC : ¬ (X =ᵐ[P] fun _ => ∫ w, X w ∂P)) :
    Real.exp (∫ w, X w ∂P) < ∫ w, Real.exp (X w) ∂P := by
  let m := ∫ w, X w ∂P
  let f := fun w => Real.exp (X w)
  let g := fun w => Real.exp m * ((X w - m) + 1)
  have hg : Integrable g P :=
    ((hi.sub (integrable_const m)).add (integrable_const 1)).const_mul _
  have heq (w : Ω) : f w = Real.exp m * Real.exp (X w - m) := by
    dsimp [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hge (w : Ω) : g w ≤ f w := by
    rw [heq]
    exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_nonneg _)
  have hlt (w : Ω) (h : X w ≠ m) : g w < f w := by
    rw [heq]
    exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr h)) (Real.exp_pos _)
  have hs : P (Function.support (f-g)) ≠ 0 := by
    intro hb
    apply hNC
    have hz : ∀ᵐ w ∂P, w ∉ Function.support (f-g) := by
      have hEq : {w | ¬ w ∉ Function.support (f-g)} = Function.support (f-g) := by
        ext w
        simp
      rwa [ae_iff, hEq]
    show ∀ᵐ w ∂P, X w = m
    filter_upwards [hz] with w hw
    by_contra hn
    exact hw ((sub_pos.mpr (hlt w hn)).ne')
  have hip := (integral_pos_iff_support_of_nonneg_ae
    (ae_of_all P fun w => sub_nonneg.mpr (hge w)) (he.sub hg)).2 (pos_iff_ne_zero.mpr hs)
  change 0 < ∫ w, f w - g w ∂P at hip
  rw [integral_sub he hg, sub_pos] at hip
  have hgE : (∫ w, g w ∂P) = Real.exp m := by
    let D := fun w => X w - m
    have hd : Integrable D P := hi.sub (integrable_const m)
    have hD : (∫ w, D w ∂P) = 0 := by
      change (∫ w, X w - m ∂P) = 0
      rw [integral_sub hi (integrable_const m)]
      simp [m, measureReal_def]
    change (∫ w, Real.exp m * (D w + (fun _ : Ω => (1:ℝ)) w) ∂P) = _
    rw [integral_const_mul, integral_add hd (integrable_const 1), hD]
    simp [measureReal_def]
  rwa [hgE] at hip
