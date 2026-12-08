-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ShearGrowth.pow_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:31.8385+00:00
-- url     : https://prove2.me/submissions/05196d32-ba26-44b4-b8e4-05637a8bee3b

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution {Γ : Type} [Group Γ] (h : Γ → ℝ) (e : ℝ → Γ)
    (he : ∀ u v, e (u + v) = e u * e v) (κ : ℝ) (hκ : 1 ≤ κ)
    (hb : ∀ u ∈ Set.Icc (-1 : ℝ) 1, ∀ x, h (x * e u) ≤ κ * h x)
    (hpos : ∀ x, 0 ≤ h x) :
    ∀ (k : ℕ) (u : ℝ), |u| ≤ k → ∀ x, h (x * e u) ≤ κ ^ k * h x := by
  have e0 : e 0 = 1 := by
    apply (mul_eq_left (a := e 0)).mp
    simpa using (he 0 0).symm
  have κ0 : 0 ≤ κ := le_trans zero_le_one hκ
  have iterate : ∀ (k : ℕ) (v : ℝ), v ∈ Set.Icc (-1 : ℝ) 1 →
      ∀ x, h (x * e ((k : ℝ) * v)) ≤ κ ^ k * h x := by
    intro k v hv
    induction k with
    | zero =>
        intro x
        simp [e0]
    | succ k ih =>
        intro x
        rw [Nat.cast_succ, add_mul, one_mul, he, ← mul_assoc]
        calc
          h ((x * e ((k : ℝ) * v)) * e v) ≤
              κ * h (x * e ((k : ℝ) * v)) := hb v hv _
          _ ≤ κ * (κ ^ k * h x) := mul_le_mul_of_nonneg_left (ih x) κ0
          _ = κ ^ (k + 1) * h x := by rw [pow_succ]; ring
  intro k u hu x
  cases k with
  | zero =>
      have hu0 : u = 0 := abs_nonpos_iff.mp (by simpa using hu)
      simp [hu0, e0]
  | succ k =>
      have hk : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
      let v : ℝ := u / (k + 1 : ℕ)
      have hv : v ∈ Set.Icc (-1 : ℝ) 1 := by
        apply abs_le.mp
        change |u / (k + 1 : ℕ)| ≤ 1
        rw [abs_div, abs_of_pos hk]
        exact (div_le_one hk).2 hu
      have hvu : ((k + 1 : ℕ) : ℝ) * v = u := by
        dsimp [v]
        rw [mul_div_cancel₀ _ (ne_of_gt hk)]
      simpa only [hvu] using iterate (k + 1) v hv x
