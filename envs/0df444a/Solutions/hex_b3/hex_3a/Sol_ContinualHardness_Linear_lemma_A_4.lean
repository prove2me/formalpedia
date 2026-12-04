-- Prove2me | solution 1 for ContinualHardness.Linear.lemma_A_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T04:12:44.35824+00:00
-- url     : https://prove2.me/submissions/068495da-37e0-4ba1-867e-19c59d8deb26

import Mathlib
import Definitions.hex_f9.hex_87.Def_ContinualHardness_Linear_Dataset
import Definitions.hex_d7.hex_59.Def_ContinualHardness_Linear_Dict

open ContinualHardness.Linear

namespace CHAux

theorem acc_dict (ε σ : ℝ) (T M : ℕ) (t : Fin T) (f : (Fin T × Fin M → ℝ) → ℤ) :
    acc (dictData ε σ T M t) f =
      ∑ a : Fin T × Fin M → Fin 3, ∑ b : Bool,
        if f (dictPoint σ t a b) = labelOf b then dictWeight ε t a / 2 else 0 := by
  unfold acc dictData
  obtain ⟨H, hH⟩ : ∃ H : (Fin T × Fin M → ℝ) × ℤ → ℝ → ℝ,
      H = fun p a => if f p.1 = p.2 then a else 0 := ⟨_, rfl⟩
  have h0 : ∀ p : (Fin T × Fin M → ℝ) × ℤ, H p 0 = 0 := fun p => by rw [hH]; simp
  have hadd : ∀ (p : (Fin T × Fin M → ℝ) × ℤ) (x y : ℝ), H p (x + y) = H p x + H p y :=
    fun p x y => by rw [hH]; dsimp only; split_ifs <;> simp
  rw [← hH, (Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [(Finsupp.sum_finset_sum_index (h := H) h0 hadd).symm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finsupp.sum_single_index (h0 _), hH]

theorem weight_sum (ε : ℝ) (T M : ℕ) (t : Fin T) :
    ∑ a : Fin T × Fin M → Fin 3, dictWeight ε t a = 1 := by
  unfold dictWeight
  rw [← Fintype.prod_sum (fun (k : Fin T × Fin M) (x : Fin 3) =>
    if k.1 = t then (if x = 0 then (1 : ℝ) else 0) else dictProb ε T x)]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [Fin.sum_univ_three]
  by_cases hk : k.1 = t
  · simp [hk]
  · simp only [if_neg hk, dictProb]
    simp
    ring

theorem lin_form (σ : ℝ) (T M : ℕ) (t : Fin T) (r : Fin T × Fin M → ℝ)
    (a : Fin T × Fin M → Fin 3) (b : Bool) :
    ∑ k, r k * dictPoint σ t a b k =
      (labelOf b : ℝ) * ∑ j : Fin M, r (t, j) +
        ∑ k : Fin T × Fin M, if k.1 = t then 0 else r k * dictVal σ (a k) := by
  have h1 : ∑ k : Fin T × Fin M, (if k.1 = t then r k else 0) = ∑ j : Fin M, r (t, j) := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single t]
    · exact Finset.sum_congr rfl fun j _ => if_pos rfl
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ => if_neg hi
    · intro h
      exact absurd (Finset.mem_univ t) h
  rw [← h1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold dictPoint
  by_cases hk : k.1 = t
  · simp only [if_pos hk]
    ring
  · simp only [if_neg hk]
    ring

end CHAux

theorem solution (ε σ : ℝ) (T M : ℕ) (hε : 0 < ε) (hεT : ε ≤ T) (hσ : 0 < σ)
    (t : Fin T) (r : Fin T × Fin M → ℝ)
    (hoff : ∀ t' : Fin T, t' ≠ t → ∀ j : Fin M, r (t', j) = 0)
    (hpos : 0 < ∑ j : Fin M, r (t, j)) :
    acc (dictData ε σ T M t) (linClf r 0) = 1 := by
  rw [CHAux.acc_dict]
  have hterm : ∀ (a : Fin T × Fin M → Fin 3) (b : Bool),
      linClf r 0 (dictPoint σ t a b) = labelOf b := by
    intro a b
    unfold linClf
    rw [CHAux.lin_form]
    have hrest : ∑ k : Fin T × Fin M, (if k.1 = t then 0 else r k * dictVal σ (a k)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k.1 = t
      · rw [if_pos hk]
      · rw [if_neg hk, hoff k.1 hk k.2, zero_mul]
    rw [hrest, add_zero, add_zero]
    unfold sgn
    cases b
    · have hl : ((labelOf false : ℤ) : ℝ) = -1 := by simp [labelOf]
      have hn : ¬ (0 < (-1 : ℝ) * ∑ j : Fin M, r (t, j)) := by linarith
      rw [hl, if_neg hn]
      rfl
    · have hl : ((labelOf true : ℤ) : ℝ) = 1 := by simp [labelOf]
      have hn : 0 < (1 : ℝ) * ∑ j : Fin M, r (t, j) := by linarith
      rw [hl, if_pos hn]
      rfl
  simp only [hterm, if_true, Fintype.sum_bool]
  rw [← CHAux.weight_sum ε T M t]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring
