-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_21_odd_closure_and_cycles
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:36:44.303132+00:00
-- url     : https://prove2.me/submissions/3c512dbe-67a8-447f-96b6-7a96daac459a

import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

theorem solution (N : ℕ) (hN : Odd N) (r : ℂ) (hr : (-r) ^ N = 1)
    (b : ℕ) (ℓ : Fin b → ℕ) (hpos : ∀ i, 1 ≤ ℓ i) (hsum : ∑ i, ℓ i = b + 1) :
    1 - r ≠ 0 ∧ ∃ i, ℓ i = 2 ∧ ∀ j, j ≠ i → ℓ j = 1 := by
  constructor
  · intro h
    have h1 : r = 1 := by linear_combination -h
    rw [h1, hN.neg_pow, one_pow] at hr
    have h2 : (2 : ℂ) = 0 := by linear_combination -hr
    norm_num at h2
  · have hd : ∑ i, (ℓ i - 1) = 1 := by
      have e : ∑ i, ℓ i = ∑ i, ((ℓ i - 1) + 1) :=
        Finset.sum_congr rfl (fun i _ => by have := hpos i; omega)
      rw [e, Finset.sum_add_distrib] at hsum
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
      omega
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin b)), ℓ i - 1 ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero (fun i hi => h i hi)] at hd
      exact absurd hd (by norm_num)
    have hsplit := Finset.add_sum_erase Finset.univ (fun j => ℓ j - 1) (Finset.mem_univ i)
    rw [hd] at hsplit
    have hrest : ∑ j ∈ Finset.univ.erase i, (ℓ j - 1) = 0 := by omega
    have hdi : ℓ i - 1 = 1 := by omega
    refine ⟨i, by have := hpos i; omega, fun j hj => ?_⟩
    have h0 : ℓ j - 1 = 0 :=
      (Finset.sum_eq_zero_iff.1 hrest) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    have := hpos j
    omega
