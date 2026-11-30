-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.entropy_model_admissible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:32:53.636127+00:00
-- url     : https://prove2.me/submissions/e0302764-f5cb-47da-acaa-1053acd63db6

import Mathlib

lemma RDPEnt.term_ge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) : x - y ≤ x * Real.log (x / y) := by
  rcases hx.lt_or_eq with hx | hx
  · have h1 : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have h2 : Real.log (x / y) = - Real.log (y / x) := by
      rw [← Real.log_inv, inv_div]
    rw [h2]
    have h3 : x * (y / x - 1) = y - x := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h1 hx.le]
  · subst hx; simp; linarith

lemma RDPEnt.term_eq (x y : ℝ) (hy : 0 < y) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hy.ne']; ring

theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (ρ : ℝ) :
    let S : Set (Fin n → ℝ) :=
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ ∑ j, p j * Real.log (p j / q j) ≤ ρ}
    (∀ p ∈ stdSimplex ℝ (Fin n), 0 ≤ ∑ j, p j * Real.log (p j / q j)) ∧
      (0 ≤ ρ → q ∈ S) ∧ IsClosed S ∧ S ⊆ stdSimplex ℝ (Fin n) := by
  intro S
  refine ⟨?_, ?_, ?_, fun p hp => hp.1⟩
  · intro p hp
    have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      RDPEnt.term_ge (p j) (q j) (hp.1 j) (hqpos j)
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self] at h
    exact h
  · intro hρ
    refine ⟨hq, ?_⟩
    have : ∀ j, q j * Real.log (q j / q j) = 0 := fun j => by
      rw [div_self (hqpos j).ne', Real.log_one, mul_zero]
    simp only [this, Finset.sum_const_zero]; exact hρ
  · have hf : (fun p : Fin n → ℝ => ∑ j, p j * Real.log (p j / q j)) =
        fun p => ∑ j, (p j * Real.log (p j) - p j * Real.log (q j)) := by
      funext p; exact Finset.sum_congr rfl fun j _ => RDPEnt.term_eq _ _ (hqpos j)
    have hc : Continuous fun p : Fin n → ℝ => ∑ j, p j * Real.log (p j / q j) := by
      rw [hf]
      refine continuous_finsetSum _ fun j _ => ?_
      exact (Real.continuous_mul_log.comp (continuous_apply j)).sub
        ((continuous_apply j).mul continuous_const)
    exact (isClosed_stdSimplex ℝ (Fin n)).inter (isClosed_le hc continuous_const)
