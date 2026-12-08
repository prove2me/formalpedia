-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_box_average_cash_minorant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:22:59.934012+00:00
-- url     : https://prove2.me/submissions/0b32bbee-edcd-45f2-85ae-7419d594f5ea

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (S K : ℝ) (e : ℝ) (he : 0 < e)
    (hI : ∀ a b, IntervalIntegrable v volume a b)
    (hM : Monotone v) (hA : ∀ z, S+K*z ≤ v z)
    (hCash : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ v b-v a) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    (∀ x, v x ≤ B x) ∧ (∀ x, S+K*x ≤ B x) ∧
      (∀ a b : ℝ, 0 ≤ a → a ≤ b → b-a ≤ B b-B a) := by
  let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
  change (∀ x, v x ≤ B x) ∧ (∀ x, S+K*x ≤ B x) ∧ _
  have hB (x : ℝ) : B x = (∫ t in e..(2*e), v (x+t))/e := by
    dsimp [B]
    rw [intervalIntegral.integral_comp_add_left]
  have hVI (x : ℝ) : IntervalIntegrable (fun t => v (x+t)) volume e (2*e) :=
    by simpa only [add_sub_cancel_left] using (hI (x+e) (x+2*e)).comp_add_left x
  have he2 : e ≤ 2*e := by linarith
  have HC (c : ℝ) : (∫ _t in e..(2*e), c) = c*e := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul]
    ring
  have hlow (x : ℝ) : v x ≤ B x := by
    rw [hB,le_div_iff₀ he,← HC]
    refine intervalIntegral.integral_mono_on he2 intervalIntegrable_const (hVI x) ?_
    intro t ht
    exact hM (by linarith [ht.1])
  refine ⟨hlow,fun x => (hA x).trans (hlow x),?_⟩
  intro a b ha hab
  change b-a ≤ B b-B a
  rw [hB a,hB b,← sub_div,le_div_iff₀ he,← HC,← intervalIntegral.integral_sub (hVI b) (hVI a)]
  refine intervalIntegral.integral_mono_on he2 intervalIntegrable_const ((hVI b).sub (hVI a)) ?_
  intro t ht
  simpa only [add_sub_add_right_eq_sub] using hCash (a+t) (b+t) (by linarith [ht.1])
    (add_le_add_left hab t)
