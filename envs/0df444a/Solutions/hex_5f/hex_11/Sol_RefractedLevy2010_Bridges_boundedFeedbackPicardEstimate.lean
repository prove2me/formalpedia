-- Prove2me | solution 1 for RefractedLevy2010.Bridges.boundedFeedbackPicardEstimate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T10:21:23.720204+00:00
-- url     : https://prove2.me/submissions/0319fa6c-6388-4d0c-9321-e2e88bc2cbd7

import Mathlib

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

theorem solution (F : ℝ → ℝ) (hF : Measurable F)
    (r : ℝ → ℝ) (hr : Measurable r) (δ L : ℝ)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hr1 : ∀ x, |r x| ≤ 1)
    (hrL : ∀ x y, |r x - r y| ≤ L * |x-y|)
    (C : ℕ → ℝ → ℝ)
    (hC0 : ∀ s, C 0 s = 0)
    (hC : ∀ n s, C (n+1) s = δ * ∫ t in (0 : ℝ)..s, r (F t - C n t)) :
    (∀ n, Measurable (C n)) ∧
    ∀ n s, 0 ≤ s → |C (n+1) s - C n s| ≤
      δ * (δ * L)^n / (n+1).factorial * s^(n+1) := by
  have integr (f : ℝ → ℝ) (hf : Measurable f) (a b : ℝ) :
      IntervalIntegrable (fun t => r (F t - f t)) volume a b :=
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
      (hr.comp (hF.sub hf)).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs, abs_one] using hr1 (F t - f t))
  have hm : ∀ n, Measurable (C n) := by
    intro n
    induction n with
    | zero =>
      convert (measurable_const : Measurable (fun _ : ℝ => (0 : ℝ))) using 1
      funext s
      exact hC0 s
    | succ n ih =>
      have hE : C (n+1) = fun s => δ * ∫ t in (0 : ℝ)..s, r (F t - C n t) := funext (hC n)
      rw [hE]
      exact (continuous_const.mul (intervalIntegral.continuous_primitive (integr _ ih) 0)).measurable
  refine ⟨hm, ?_⟩
  intro n
  induction n with
  | zero =>
    intro s hs
    have hb : |∫ t in (0 : ℝ)..s, r (F t - C 0 t)| ≤ |s - 0| := by
      simpa only [Real.norm_eq_abs, one_mul] using
        (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s) (C := 1) (f := fun t => r (F t - C 0 t))
          (fun t _ => by simpa only [Real.norm_eq_abs] using hr1 (F t - C 0 t)))
    rw [hC 0 s, hC0 s, sub_zero, abs_mul, abs_of_nonneg hδ]
    simpa [abs_of_nonneg hs] using mul_le_mul_of_nonneg_left hb hδ
  | succ n ih =>
    intro s hs
    let K : ℝ := δ * (δ * L)^n / (n+1).factorial
    have hfun : ∀ t ∈ Icc 0 s,
        ‖r (F t - C (n+1) t) - r (F t - C n t)‖ ≤ (L*K)*t^(n+1) := by
      intro t ht
      rw [Real.norm_eq_abs]
      calc
        _ ≤ L * |(F t - C (n+1) t) - (F t - C n t)| := hrL _ _
        _ = L * |C (n+1) t - C n t| := by
          congr 1
          rw [← abs_neg (C (n+1) t - C n t)]
          congr 1
          ring
        _ ≤ (L*K)*t^(n+1) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (ih t ht.1) hL
    have hI := intervalIntegral.norm_integral_le_of_norm_le hs
      (Eventually.of_forall fun t ht => hfun t ⟨ht.1.le,ht.2⟩)
      ((continuous_const.mul (continuous_id.pow (n+1))).intervalIntegrable (μ := volume) 0 s)
    have hI' :
        |∫ t in (0 : ℝ)..s, r (F t - C (n+1) t) - r (F t - C n t)| ≤
        (L*K) * (s^(n+2) / (n+2 : ℕ)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow] at hI
      simp only [Real.norm_eq_abs, Nat.cast_add, Nat.cast_one, zero_pow (Nat.succ_ne_zero _), sub_zero] at hI
      convert hI using 1 <;> push_cast <;> ring
    rw [hC (n+1) s, hC n s, ← mul_sub,
      ← intervalIntegral.integral_sub (integr _ (hm (n+1)) 0 s) (integr _ (hm n) 0 s),
      abs_mul, abs_of_nonneg hδ]
    refine (mul_le_mul_of_nonneg_left hI' hδ).trans_eq ?_
    have hn : (0 : ℝ) < ((n+1).factorial : ℝ) := by positivity
    have hn' : (0 : ℝ) < (↑(n+2) : ℝ) := by positivity
    change δ * (L*K * (s^(n+2) / (↑(n+2) : ℝ))) =
      δ * (δ*L)^(n+1) / ((n+2).factorial : ℝ) * s^(n+2)
    rw [show (n+2).factorial = (n+2) * (n+1).factorial from Nat.factorial_succ (n+1),
      Nat.cast_mul, pow_succ (δ*L) n]
    dsimp [K]
    field_simp
    <;> ring
