-- Prove2me | solution 1 for MindUploadReproducibility.paired_spread_bounds
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:58:50.79515+00:00
-- url     : https://prove2.me/submissions/f94b1d9d-3141-448d-9429-ac0a573202c0

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators

/-- Expansion of the squared deviation for an arbitrary pairing `τ`. -/
lemma paired_sq_expand (n : ℕ) (a b : Fin n → ℝ) (m : ℝ) (τ : Equiv.Perm (Fin n)) :
    (∑ i, (a i - b (τ i) - m)^2)
      = (∑ i, (a i - m)^2) + (∑ i, b i ^ 2) - 2 * ∑ i, (a i - m) * b (τ i) := by
  have hb : (∑ i, b (τ i) ^ 2) = ∑ i, b i ^ 2 := Equiv.sum_comp τ (fun i => b i ^ 2)
  rw [← hb, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem solution
    (n : ℕ) (a b : Fin n → ℝ) (ha : Monotone a) (hb : Monotone b)
    (m : ℝ) (σ : Equiv.Perm (Fin n)) :
    (∑ i, (a i - b (σ i))) = (∑ i, (a i - b i)) ∧
    (∑ i, (a i - b i - m)^2) ≤ (∑ i, (a i - b (σ i) - m)^2) ∧
    (∑ i, (a i - b (σ i) - m)^2) ≤ (∑ i, (a i - b (Fin.revPerm i) - m)^2) := by
  have ham : Monotone fun i => a i - m := fun i j h => by simpa using ha h
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Equiv.sum_comp σ b]
  · have h1 := paired_sq_expand n a b m σ
    have h0 := paired_sq_expand n a b m (Equiv.refl _)
    simp only [Equiv.refl_apply] at h0
    have hle : (∑ i, (a i - m) * b (σ i)) ≤ ∑ i, (a i - m) * b i :=
      (ham.monovary hb).sum_mul_comp_perm_le_sum_mul
    linarith
  · have hr := paired_sq_expand n a b m Fin.revPerm
    have h1 := paired_sq_expand n a b m σ
    have hanti : Antitone fun i => b (Fin.revPerm i) := fun i j h => by
      simp only [Fin.revPerm_apply]; exact hb (Fin.rev_le_rev.mpr h)
    have hle := (ham.antivary hanti).sum_mul_le_sum_mul_comp_perm (σ := σ.trans Fin.revPerm)
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev] at hle
    simp only [Fin.revPerm_apply] at hr ⊢
    linarith
