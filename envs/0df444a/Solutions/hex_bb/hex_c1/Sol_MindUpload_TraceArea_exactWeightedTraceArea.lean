-- Prove2me | solution 1 for MindUpload.TraceArea.exactWeightedTraceArea
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T03:10:40.963933+00:00
-- url     : https://prove2.me/submissions/2e7b9f5f-e742-4451-8e1c-922e9bbcb433

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators


def RateBound (k : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → f x - k*(y-x) ≤ f y ∧ f y ≤ f x + k*(y-x)

theorem solution
    {I : Type*} [Fintype I] (time w : I → ℝ) (T k a b z : ℝ)
    (hT : 0 ≤ T) (hk : 0 ≤ k) (hab : |b-a| ≤ k*T)
    (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ time i ∧ time i ≤ T) :
    let L := ∑ i, w i * max (a-k*time i) (b-k*(T-time i))
    let U := ∑ i, w i * min (a+k*time i) (b+k*(T-time i))
    (∃ f : ℝ → ℝ, RateBound k f ∧ f 0 = a ∧ f T = b ∧
      (∑ i, w i * f (time i)) = z) ↔ L ≤ z ∧ z ≤ U := by
  dsimp only
  have hab' := abs_le.1 hab
  have comb : ∀ (g h : ℝ → ℝ) (l : ℝ), RateBound k g → RateBound k h → 0 ≤ l → l ≤ 1 →
      RateBound k (fun t => (1-l) * g t + l * h t) := by
    intro g h l hg hh hl0 hl1 x y hxy
    obtain ⟨g1, g2⟩ := hg x y hxy
    obtain ⟨h1, h2⟩ := hh x y hxy
    have l1 : 0 ≤ 1 - l := by linarith
    have e1 := mul_le_mul_of_nonneg_left g1 l1
    have e2 := mul_le_mul_of_nonneg_left g2 l1
    have e3 := mul_le_mul_of_nonneg_left h1 hl0
    have e4 := mul_le_mul_of_nonneg_left h2 hl0
    constructor <;> nlinarith
  have gR : RateBound k (fun t => max (a-k*t) (b-k*(T-t))) := by
    intro x y hxy
    have := mul_nonneg hk (sub_nonneg.2 hxy)
    dsimp only
    constructor
    · rw [sub_le_iff_le_add]
      apply max_le
      · have := le_max_left (a-k*y) (b-k*(T-y)); nlinarith
      · have := le_max_right (a-k*y) (b-k*(T-y)); nlinarith
    · apply max_le
      · have := le_max_left (a-k*x) (b-k*(T-x)); nlinarith
      · have := le_max_right (a-k*x) (b-k*(T-x)); nlinarith
  have hR : RateBound k (fun t => min (a+k*t) (b+k*(T-t))) := by
    intro x y hxy
    have := mul_nonneg hk (sub_nonneg.2 hxy)
    dsimp only
    constructor
    · apply le_min
      · have := min_le_left (a+k*x) (b+k*(T-x)); nlinarith
      · have := min_le_right (a+k*x) (b+k*(T-x)); nlinarith
    · rw [← sub_le_iff_le_add]
      apply le_min
      · have := min_le_left (a+k*y) (b+k*(T-y)); nlinarith
      · have := min_le_right (a+k*y) (b+k*(T-y)); nlinarith
  have g0 : max (a-k*0) (b-k*(T-0)) = a := by
    rw [max_eq_left (by nlinarith)]; ring
  have gT : max (a-k*T) (b-k*(T-T)) = b := by
    rw [max_eq_right (by nlinarith)]; ring
  have h0 : min (a+k*0) (b+k*(T-0)) = a := by
    rw [min_eq_left (by nlinarith)]; ring
  have hT' : min (a+k*T) (b+k*(T-T)) = b := by
    rw [min_eq_right (by nlinarith)]; ring
  set Ls := ∑ i, w i * max (a-k*time i) (b-k*(T-time i)) with hLs
  set Us := ∑ i, w i * min (a+k*time i) (b+k*(T-time i)) with hUs
  constructor
  · rintro ⟨f, hf, hf0, hfT, hz⟩
    have key : ∀ i, max (a-k*time i) (b-k*(T-time i)) ≤ f (time i) ∧
        f (time i) ≤ min (a+k*time i) (b+k*(T-time i)) := by
      intro i
      obtain ⟨h1, h2⟩ := ht i
      have A := hf 0 (time i) h1
      have B := hf (time i) T h2
      rw [hf0] at A; rw [hfT] at B
      have := mul_nonneg hk h1
      have := mul_nonneg hk (sub_nonneg.2 h2)
      refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩ <;> nlinarith [A.1, A.2, B.1, B.2]
    rw [← hz]
    constructor
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i).1 (hw i)
    · exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (key i).2 (hw i)
  · rintro ⟨hL, hU⟩
    have sumf : ∀ l : ℝ, (∑ i, w i * ((1-l) * max (a-k*time i) (b-k*(T-time i)) +
        l * min (a+k*time i) (b+k*(T-time i)))) = (1-l) * Ls + l * Us := by
      intro l
      rw [hLs, hUs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    by_cases hLU : Ls = Us
    · refine ⟨fun t => (1-0) * max (a-k*t) (b-k*(T-t)) + 0 * min (a+k*t) (b+k*(T-t)),
        comb _ _ 0 gR hR le_rfl zero_le_one, ?_, ?_, ?_⟩
      · simp only; rw [g0, h0]; ring
      · simp only; rw [gT, hT']; ring
      · rw [sumf]; linarith
    · have hlt : 0 < Us - Ls := by
        rcases lt_or_eq_of_le (le_trans hL hU) with h | h
        · linarith
        · exact absurd h hLU
      set l := (z - Ls) / (Us - Ls) with hl
      have hl0 : 0 ≤ l := div_nonneg (by linarith) hlt.le
      have hl1 : l ≤ 1 := (div_le_one hlt).2 (by linarith)
      refine ⟨fun t => (1-l) * max (a-k*t) (b-k*(T-t)) + l * min (a+k*t) (b+k*(T-t)),
        comb _ _ l gR hR hl0 hl1, ?_, ?_, ?_⟩
      · simp only; rw [g0, h0]; ring
      · simp only; rw [gT, hT']; ring
      · rw [sumf, hl]
        field_simp
        ring


