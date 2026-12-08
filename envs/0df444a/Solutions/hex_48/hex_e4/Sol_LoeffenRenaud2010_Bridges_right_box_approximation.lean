-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.right_box_approximation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T14:29:58.616488+00:00
-- url     : https://prove2.me/submissions/9423b24f-bc1c-42e3-a504-e4064fb8c329

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
open scoped Interval Topology ContDiff
set_option autoImplicit false

theorem solution (v : ℝ → ℝ) (hI : ∀ a b, IntervalIntegrable v volume a b)
    (hC : ContDiffOn ℝ 1 v (Ioi 0)) (hM : Monotone v)
    (e : ℝ) (he : 0 < e) :
    let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
    (∀ x > -e, HasDerivAt B ((v (x+2*e)-v (x+e))/e) x) →
    Continuous B ∧ ContDiffOn ℝ 2 B (Ioi (-e)) ∧ ∀ x, B x ≤ v (x+2*e) := by
  let B := fun x => (∫ t in (x+e)..(x+2*e), v t)/e
  let H := fun x => (v (x+2*e)-v (x+e))/e
  change (∀ x > -e, HasDerivAt B (H x) x) → Continuous B ∧ _ ∧ ∀ x, B x ≤ v (x+2*e)
  intro hB
  have Hc : ContDiffOn ℝ 1 H (Ioi (-e)) := by
    have H₁ : ContDiffOn ℝ 1 (fun z : ℝ => z+2*e) (Ioi (-e)) :=
      (contDiff_id.add contDiff_const).contDiffOn
    have H₂ : ContDiffOn ℝ 1 (fun z : ℝ => z+e) (Ioi (-e)) :=
      (contDiff_id.add contDiff_const).contDiffOn
    exact ((hC.comp H₁ (fun x hx => by change 0 < x+2*e; linarith [mem_Ioi.mp hx])).sub
      (hC.comp H₂ (fun x hx => by change 0 < x+e; linarith [mem_Ioi.mp hx]))).div_const e
  have hbC : Continuous B := by
    let G := fun z => ∫ t in (0 : ℝ)..z, v t
    have hg : Continuous G := intervalIntegral.continuous_primitive hI 0
    have hEq : B = fun x => (G (x+2*e)-G (x+e))/e := by
      funext x
      dsimp [B,G]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (x+e)) (hI (x+e) (x+2*e))]
      ring
    rw [hEq]
    fun_prop
  refine ⟨hbC,?_ ,?_⟩
  · rw [show (2 : ℕ∞ω) = 1+1 from rfl,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun x hx => (hB x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    exact Hc.congr (fun x hx => (hB x hx).deriv)
  · intro x
    have hab : x+e ≤ x+2*e := by linarith
    have h := intervalIntegral.integral_mono_on hab (hI (x+e) (x+2*e))
      (intervalIntegrable_const (c := v (x+2*e))) (fun t ht => hM ht.2)
    rw [intervalIntegral.integral_const,smul_eq_mul] at h
    apply (div_le_iff₀ he).mpr
    rw [show x+2*e-(x+e)=e by ring] at h
    simpa only [mul_comm e] using h
