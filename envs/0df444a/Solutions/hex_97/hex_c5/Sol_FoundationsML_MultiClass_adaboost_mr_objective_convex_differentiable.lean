-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_objective_convex_differentiable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:24.153413+00:00
-- url     : https://prove2.me/submissions/8514cce0-dca2-44bc-a620-88d4a7d34127

import Mathlib

theorem solution {X : Type*} (k m N : ℕ)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) ∧
    Differentiable ℝ (fun α : Fin N → ℝ => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) := by
  -- each exponent is a linear function of α
  set L : Fin m → Fin k → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun i l =>
    { toFun := fun α => -((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))
      map_add' := by
        intro a b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum]; ring } with hL
  have hfun : (fun α : Fin N → ℝ => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) =
      fun α => ∑ i, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp (L i l α) := rfl
  rw [hfun]
  constructor
  · have hc : ∀ i l, ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => Real.exp (L i l α)) := by
      intro i l
      have := convexOn_exp.comp_linearMap (L i l)
      rw [Set.preimage_univ] at this
      exact this
    have hsum : ∀ (T : Finset (Fin k)) (i : Fin m),
        ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ l ∈ T, Real.exp (L i l α)) := by
      intro T i
      induction T using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hc i a).add ih
    have hsum2 : ∀ (T : Finset (Fin m)),
        ConvexOn ℝ Set.univ (fun α : Fin N → ℝ =>
          ∑ i ∈ T, ∑ l ∈ Finset.univ.erase (S i).2, Real.exp (L i l α)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsum _ a).add ih
    exact hsum2 Finset.univ
  · intro α
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro l _
    exact ((L i l).toContinuousLinearMap.differentiableAt).exp
