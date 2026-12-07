-- Prove2me | solution 1 for CalendarDependentRM.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T12:00:48.124398+00:00
-- url     : https://prove2.me/submissions/d4a64e6b-3b5f-44e1-b5be-47dbe1d19089

import Mathlib
import Definitions.hex_bc.hex_86.Def_CalendarDependentRM_Instance_Jtilde

open scoped Classical

namespace CalendarDependentRM

lemma lb1_term_le (l g : ℝ) (hl : 0 ≤ l) (b : Bool) :
    l * (g * ((b.toNat : ℕ) : ℝ)) ≤ l * max g 0 := by
  apply mul_le_mul_of_nonneg_left _ hl
  cases b <;> simp

lemma lb1_term_eq (l g : ℝ) :
    l * (g * (((decide (0 < g)).toNat : ℕ) : ℝ)) = l * max g 0 := by
  by_cases h : 0 < g
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (not_lt.mp h)]

lemma lb1_alg {R : Type*} [Fintype R] (l f n θ b1 b2 : ℝ) (α1 α2 m a yv : R → ℝ) :
    l * (f * n + θ * (∑ x, α1 x * (yv x - a x * n) + b1) +
        (1 - θ) * (∑ x, α2 x * (yv x - a x * n) + b2)) + ∑ x, l * m x * (yv x - a x * n) =
      l * ((f - ∑ x, a x * (m x + θ * α1 x + (1 - θ) * α2 x)) * n) +
        l * (∑ x, (m x + θ * α1 x + (1 - θ) * α2 x) * yv x + θ * b1 + (1 - θ) * b2) := by
  have e1 : ∀ c : R → ℝ, ∑ x, c x * (yv x - a x * n) = ∑ x, c x * yv x - n * ∑ x, a x * c x := by
    intro c; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e2 : ∑ x, l * m x * (yv x - a x * n) = l * (∑ x, m x * (yv x - a x * n)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have e3 : ∑ x, a x * (m x + θ * α1 x + (1 - θ) * α2 x) =
      ∑ x, a x * m x + θ * ∑ x, a x * α1 x + (1 - θ) * ∑ x, a x * α2 x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have e4 : ∑ x, (m x + θ * α1 x + (1 - θ) * α2 x) * yv x =
      ∑ x, m x * yv x + θ * ∑ x, α1 x * yv x + (1 - θ) * ∑ x, α2 x * yv x := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [e2, e1, e1, e1, e3, e4]; ring

theorem lb1_aux {R J : Type*} [Fintype R] [Fintype J] {K T : ℕ} (I : Instance R J K T)
    (μ : Fin K → R → Fin T → Fin T → ℝ) (k t : ℕ) (y : R → ℤ) (q : Fin T) :
    I.Jtilde μ k t y q = ∑ i, I.alpha μ k t i q * (y i : ℝ) + I.beta μ k t q := by
  rw [Instance.Jtilde, Instance.beta]
  split_ifs with h
  · set kk : Fin K := ⟨k, h.1⟩
    set tt : Fin T := ⟨t, h.2⟩
    set θ := I.chain.theta kk t q
    have hα : ∀ i, I.alpha μ k t i q =
        μ kk i tt q + θ * I.alpha μ k (t + 1) i q + (1 - θ) * I.alpha μ (k + 1) 0 i tt := by
      intro i; rw [Instance.alpha, dif_pos h]
    set g : J → ℝ := fun j => I.f j - ∑ i, (I.a i j : ℝ) * I.alpha μ k t i q
    set C := ∑ i, I.alpha μ k t i q * (y i : ℝ) + θ * I.beta μ k (t + 1) q +
      (1 - θ) * I.beta μ (k + 1) 0 tt
    have key : ∀ u : J → Bool,
        (∑ j, I.lam kk tt j *
          (I.f j * ((u j).toNat : ℝ) +
            θ * I.Jtilde μ k (t + 1) (fun i => y i - (I.a i j : ℤ) * ((u j).toNat : ℤ)) q +
            (1 - θ) * I.Jtilde μ (k + 1) 0 (fun i => y i - (I.a i j : ℤ) * ((u j).toNat : ℤ)) tt)) +
        ∑ i, ∑ j, I.lam kk tt j * μ kk i tt q * ((y i : ℝ) - (I.a i j : ℝ) * ((u j).toNat : ℝ)) =
        ∑ j, I.lam kk tt j * (g j * ((u j).toNat : ℝ)) + C := by
      intro u
      have hC : C = ∑ j, I.lam kk tt j * C := by
        rw [← Finset.sum_mul, I.lam_sum, one_mul]
      rw [hC, ← Finset.sum_add_distrib, Finset.sum_comm (f := fun i j => _), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lb1_aux I μ k (t + 1), lb1_aux I μ (k + 1) 0]
      simp only [g, C, hα]
      push_cast
      exact lb1_alg _ _ _ _ _ _ _ _ _ (fun x => (I.a x j : ℝ)) (fun x => (y x : ℝ))
    apply le_antisymm
    · apply Finset.sup'_le
      intro u _
      rw [key u]
      have : ∑ j, I.lam kk tt j * (g j * ((u j).toNat : ℝ)) ≤ ∑ j, I.lam kk tt j * max (g j) 0 :=
        Finset.sum_le_sum fun j _ => lb1_term_le _ _ (I.lam_nonneg _ _ _) _
      simp only [C, g] at this ⊢
      linarith
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (fun j => decide (0 < g j))))
      rw [key]
      simp only [lb1_term_eq]
      simp only [C, g]
      linarith
  · have : ∀ i, I.alpha μ k t i q = 0 := fun i => by rw [Instance.alpha, dif_neg h]
    simp [this]
termination_by (K - k, T - t)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)

end CalendarDependentRM

theorem solution {R J : Type*} [Fintype R] [Fintype J] {K T : ℕ} (I : CalendarDependentRM.Instance R J K T)
    (μ : Fin K → R → Fin T → Fin T → ℝ) (k : Fin K) (t : Fin T) (y : R → ℤ) (q : Fin T) :
    I.Jtilde μ k t y q = ∑ i, I.alpha μ k t i q * (y i : ℝ) + I.beta μ k t q :=
  CalendarDependentRM.lb1_aux I μ k t y q
