-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_4_5_walsh_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:10:01.824097+00:00
-- url     : https://prove2.me/submissions/18d2fac1-748b-49cf-aa26-6ae72c7d6d6f

import Mathlib

theorem solution {r : ℕ} (ft : (Fin r → Bool) → ℂ) :
    let f : (Fin r → Bool) → ℂ := fun x =>
      ∑ y, (-1 : ℂ) ^ (Finset.univ.filter (fun i => x i && y i)).card * ft y
    let wt : (Fin r → Bool) → ℕ := fun y => (Finset.univ.filter (fun i => y i)).card
    ((∀ y, ft y ≠ 0 → Even (wt y)) → ∀ x, f (fun i => !x i) = f x) ∧
    ((∀ y, ft y ≠ 0 → Odd (wt y)) → ∀ x, f (fun i => !x i) = - f x) ∧
    (!![(1 : ℂ), 1; 1, -1].transpose * !![0, 1; 1, 0] * !![(1 : ℂ), 1; 1, -1]
        = (2 : ℂ) • !![(1 : ℂ), 0; 0, -1]) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℂ,
      ((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]) * (B * !![0, 1; 1, 0]) * !![(1 : ℂ), 1; 1, -1] =
        (2 : ℂ) • ((((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]) * B *
          ((1 / 2 : ℂ) • !![(1 : ℂ), 1; 1, -1]).transpose) * !![(1 : ℂ), 0; 0, -1])) := by
  intro f wt
  -- sign relation between x̄ and x
  have hsplit : ∀ x y : Fin r → Bool,
      (Finset.univ.filter (fun i => (!x i) && y i)).card
        + (Finset.univ.filter (fun i => x i && y i)).card = wt y := by
    intro x y
    simp only [wt]
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; cases hx : x i <;> cases hy : y i <;> simp [hx, hy]
    · rw [Finset.disjoint_filter]; intro i _; cases hx : x i <;> simp [hx]
  have hsign : ∀ x y : Fin r → Bool,
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => (!x i) && y i)).card
        = (-1) ^ wt y * (-1) ^ (Finset.univ.filter (fun i => x i && y i)).card := by
    intro x y
    rw [← hsplit x y, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hev x
    simp only [f]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : ft y = 0
    · simp [hy]
    · rw [hsign, (hev y hy).neg_one_pow, one_mul]
  · intro hodd x
    simp only [f]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hy : ft y = 0
    · simp [hy]
    · rw [hsign, (hodd y hy).neg_one_pow]; ring
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro B
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.transpose_apply,
      smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
