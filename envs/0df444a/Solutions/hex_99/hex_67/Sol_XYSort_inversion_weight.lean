-- Prove2me | solution 1 for XYSort.inversion_weight
-- status  : ACCEPTED   (prove)
-- author  : @orz
-- created : 2026-12-15T19:40:01.569938+00:00
-- url     : https://prove2.me/submissions/3c325c5c-a19c-44cb-b2b3-95de8bd77a76

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

open Finset

private lemma inv_subsum {α β : Type} [Fintype β] (s : Finset α) (g : α → β)
    (hg : Set.InjOn g (↑s : Set α)) (f : β → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i ∈ s, f (g i) ≤ ∑ j, f j := by
  classical
  rw [← sum_image hg]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

theorem solution {n : ℕ} (r : Fin n → ℕ)
    (M : Finset (Fin n × Fin n))
    (hinv : ∀ p ∈ M, p.1 < p.2 ∧ r p.2 < r p.1)
    (hl : Set.InjOn Prod.fst (↑M : Set (Fin n × Fin n)))
    (hr : Set.InjOn Prod.snd (↑M : Set (Fin n × Fin n))) :
    (M.card : ℝ) ≤ 2 * ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ r j < r i then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0 := by
  let w (i j : Fin n) : ℝ := if i < j ∧ r j < r i then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0
  have hw (i j : Fin n) : 0 ≤ w i j := by
    unfold w
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  have hpair (i j : Fin n) (hij : i < j) (hrij : r j < r i) :
      1 ≤ (∑ k, w i k) + ∑ k, w k j := by
    let d := j.val - i.val
    have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (by unfold d; omega)
    let f (t : Fin d) : Fin n := ⟨i.val + t.val + 1, by unfold d at t; omega⟩
    have hf : Function.Injective f := by
      intro t u h
      have he := congrArg Fin.val h
      dsimp [f] at he
      omega
    calc
      1 = ∑ _ : Fin d, (d : ℝ)⁻¹ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hd.ne']
      _ ≤ ∑ t : Fin d, (w i (f t) + w (f t) j) := by
        apply sum_le_sum
        intro t _
        have ht : i < f t := by change i.val < i.val + t.val + 1; omega
        have ht' : f t ≤ j := by change i.val + t.val + 1 ≤ j.val; unfold d at t; omega
        by_cases h : r (f t) < r i
        · refine le_add_of_le_of_nonneg ?_ (hw _ _)
          rw [show w i (f t) = _ from if_pos (And.intro ht h)]
          exact (inv_le_inv₀ hd (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by unfold d; omega))
        · have htj : f t < j := lt_of_le_of_ne ht' (fun e => h (e.symm ▸ hrij))
          refine le_add_of_nonneg_of_le (hw _ _) ?_
          rw [show w (f t) j = _ from if_pos (And.intro htj (show r j < r (f t) by omega))]
          exact (inv_le_inv₀ hd (Nat.cast_pos.mpr (by omega))).mpr (Nat.cast_le.mpr (by unfold d; omega))
      _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (inv_subsum univ f hf.injOn (w i) (hw i))
          (inv_subsum univ f hf.injOn (fun k => w k j) (fun k => hw k j))
  change (M.card : ℝ) ≤ 2 * ∑ i, ∑ j, w i j
  calc
    _ = ∑ _ ∈ M, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ M, ((∑ k, w p.1 k) + ∑ k, w k p.2) :=
      sum_le_sum (fun p hp => hpair _ _ (hinv p hp).1 (hinv p hp).2)
    _ ≤ (∑ i, ∑ j, w i j) + ∑ j, ∑ i, w i j := by
      rw [sum_add_distrib]
      exact add_le_add (inv_subsum M Prod.fst hl (fun i => ∑ j, w i j)
        (fun i => sum_nonneg (fun j _ => hw i j)))
        (inv_subsum M Prod.snd hr (fun j => ∑ i, w i j)
        (fun j => sum_nonneg (fun i _ => hw i j)))
    _ = _ := by rw [two_mul, sum_comm (f := fun j i => w i j)]
