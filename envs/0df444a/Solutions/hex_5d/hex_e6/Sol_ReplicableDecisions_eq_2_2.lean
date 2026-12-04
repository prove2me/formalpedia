-- Prove2me | solution 1 for ReplicableDecisions.eq_2_2
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T00:37:29.084183+00:00
-- url     : https://prove2.me/submissions/c8112497-10c1-4927-acde-4677c951098e

import Mathlib
import Definitions.hex_b0.hex_a2.Def_ReplicableDecisions_hellinger
import Definitions.hex_cc.hex_f1.Def_ReplicableDecisions_Experiment

open ReplicableDecisions

namespace ReplicableDecisionsAux

theorem bc_def {α : Type} [Fintype α] (A B : α → ℝ) :
    FuchsVdGraaf.bhattacharyya A B = ∑ a, Real.sqrt (A a * B a) := rfl

theorem tv_le {α : Type} [Fintype α] (A B : α → ℝ) (hA0 : ∀ a, 0 ≤ A a) (hB0 : ∀ a, 0 ≤ B a)
    (hA1 : ∑ a, A a = 1) (hB1 : ∑ a, B a = 1) :
    tv A B ≤ Real.sqrt (2 * (1 - FuchsVdGraaf.bhattacharyya A B)) ∧
      0 ≤ FuchsVdGraaf.bhattacharyya A B ∧ FuchsVdGraaf.bhattacharyya A B ≤ 1 := by
  set bc := FuchsVdGraaf.bhattacharyya A B with hbc
  have hsq : ∀ a, Real.sqrt (A a * B a) = Real.sqrt (A a) * Real.sqrt (B a) := fun a =>
    Real.sqrt_mul (hA0 a) _
  have e1 : ∑ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 = 2 - 2 * bc := by
    have : ∀ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 =
        A a + B a - 2 * Real.sqrt (A a * B a) := fun a => by
      rw [hsq, sub_sq, Real.sq_sqrt (hA0 a), Real.sq_sqrt (hB0 a)]; ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hA1, hB1,
      hbc, bc_def]
    ring
  have e2 : ∑ a, (Real.sqrt (A a) + Real.sqrt (B a)) ^ 2 = 2 + 2 * bc := by
    have : ∀ a, (Real.sqrt (A a) + Real.sqrt (B a)) ^ 2 =
        A a + B a + 2 * Real.sqrt (A a * B a) := fun a => by
      rw [hsq, add_sq, Real.sq_sqrt (hA0 a), Real.sq_sqrt (hB0 a)]; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hA1, hB1, hbc, bc_def]
    ring
  have hbc0 : 0 ≤ bc := by
    rw [hbc, bc_def]
    exact Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _
  have hbc1 : bc ≤ 1 := by
    have : 0 ≤ ∑ a, (Real.sqrt (A a) - Real.sqrt (B a)) ^ 2 :=
      Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [e1] at this
    linarith
  have habs : ∀ a, |A a - B a| =
      |Real.sqrt (A a) - Real.sqrt (B a)| * (Real.sqrt (A a) + Real.sqrt (B a)) := by
    intro a
    have : A a - B a = (Real.sqrt (A a) - Real.sqrt (B a)) *
        (Real.sqrt (A a) + Real.sqrt (B a)) := by
      have h1 := Real.mul_self_sqrt (hA0 a)
      have h2 := Real.mul_self_sqrt (hB0 a)
      nlinarith
    rw [this, abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => |Real.sqrt (A a) - Real.sqrt (B a)|) (fun a => Real.sqrt (A a) + Real.sqrt (B a))
  simp only [sq_abs, e1, e2, ← habs] at hcs
  have hS0 : 0 ≤ ∑ a, |A a - B a| := Finset.sum_nonneg fun a _ => abs_nonneg _
  refine ⟨?_, hbc0, hbc1⟩
  unfold tv
  apply Real.le_sqrt_of_sq_le
  nlinarith

theorem prod_sum {α : Type} [Fintype α] [DecidableEq α] (A : α → ℝ) (n : ℕ) :
    ∑ x : Fin n → α, ∏ j, A (x j) = (∑ a, A a) ^ n := by
  have := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset α)) (fun _ a => A a)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  simp

end ReplicableDecisionsAux

theorem solution {Z : Type} [Fintype Z] {P Q : Z → ℝ}
    (hP : P ∈ stdSimplex ℝ Z) (hQ : Q ∈ stdSimplex ℝ Z) (n : ℕ) :
    tv (productLaw P (n := n)) (productLaw Q (n := n)) ≤
        Real.sqrt (2 * (1 - (1 - hellingerSq P Q) ^ n)) ∧
      Real.sqrt (2 * (1 - (1 - hellingerSq P Q) ^ n)) ≤
        Real.sqrt (2 * n) * hellinger P Q := by
  classical
  open ReplicableDecisionsAux in
  obtain ⟨hP0, hP1⟩ := hP
  obtain ⟨hQ0, hQ1⟩ := hQ
  obtain ⟨-, hb0, hb1⟩ := tv_le P Q hP0 hQ0 hP1 hQ1
  have hh : 1 - hellingerSq P Q = FuchsVdGraaf.bhattacharyya P Q := by
    unfold hellingerSq; ring
  have hbcn : FuchsVdGraaf.bhattacharyya (productLaw P (n := n)) (productLaw Q (n := n)) =
      FuchsVdGraaf.bhattacharyya P Q ^ n := by
    rw [bc_def, bc_def, ← prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold productLaw
    rw [← Finset.prod_mul_distrib, Real.sqrt_prod _ (fun j _ => mul_nonneg (hP0 _) (hQ0 _))]
  constructor
  · have h := (tv_le (productLaw P (n := n)) (productLaw Q (n := n))
      (fun x => Finset.prod_nonneg fun j _ => hP0 _) (fun x => Finset.prod_nonneg fun j _ => hQ0 _)
      (by unfold productLaw; rw [prod_sum, hP1, one_pow])
      (by unfold productLaw; rw [prod_sum, hQ1, one_pow])).1
    rw [hbcn] at h
    rw [hh]
    exact h
  · unfold hellinger
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hs0 : 0 ≤ hellingerSq P Q := by unfold hellingerSq; linarith
    have hs1 : hellingerSq P Q ≤ 1 := by unfold hellingerSq; linarith
    have hbern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -hellingerSq P Q by linarith) n
    have e : (1 + -hellingerSq P Q) = 1 - hellingerSq P Q := by ring
    rw [e] at hbern
    nlinarith
