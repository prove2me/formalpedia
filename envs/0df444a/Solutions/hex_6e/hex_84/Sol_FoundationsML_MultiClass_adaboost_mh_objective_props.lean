-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_objective_props
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:55:29.221757+00:00
-- url     : https://prove2.me/submissions/280a2850-bd0f-46ce-9786-149f5ff71fd5

import Mathlib

theorem solution {X : Type*} (k m N : ℕ) (S : Fin m → X)
    (y : Fin m → Fin k → Bool) (h : Fin N → X × Fin k → ℝ) :
    ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i, ∑ l,
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    Differentiable ℝ (fun α : Fin N → ℝ => ∑ i, ∑ l,
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) ∧
    ∀ α : Fin N → ℝ, (∑ i, ∑ l,
      (if (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l) ≤ 0 then (1 : ℝ) else 0)) ≤
      ∑ i, ∑ l, Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))) := by
  set L : Fin m → Fin k → (Fin N → ℝ) →ₗ[ℝ] ℝ := fun i l =>
    { toFun := fun α => -((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l))
      map_add' := by
        intro a b; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := by
        intro c a; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          ← Finset.mul_sum]; ring } with hL
  have hfun : (fun α : Fin N → ℝ => ∑ i, ∑ l,
      Real.exp (-((if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l)))) =
      fun α => ∑ i, ∑ l, Real.exp (L i l α) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]
    have hc : ∀ i l, ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => Real.exp (L i l α)) := by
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
        ConvexOn ℝ Set.univ (fun α : Fin N → ℝ => ∑ i ∈ T, ∑ l, Real.exp (L i l α)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa using convexOn_const (0 : ℝ) convex_univ
      | insert a T ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hsum _ a).add ih
    exact hsum2 Finset.univ
  · rw [hfun]
    intro α
    apply DifferentiableAt.fun_sum
    intro i _
    apply DifferentiableAt.fun_sum
    intro l _
    exact ((L i l).toContinuousLinearMap.differentiableAt).exp
  · intro α
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    by_cases hu : (if y i l then (1 : ℝ) else -1) * ∑ j, α j * h j (S i, l) ≤ 0
    · rw [if_pos hu]; exact Real.one_le_exp (by linarith)
    · rw [if_neg hu]; exact (Real.exp_pos _).le
