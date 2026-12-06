-- Prove2me | solution 1 for LowDiameterNashWilliams.Main.Supplement.claim_6_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:34:49.472237+00:00
-- url     : https://prove2.me/submissions/46178110-bb1d-45bc-bdbf-5e9986e8355e

import Mathlib
import Definitions.hex_f2.hex_d9.Def_LowDiameterNashWilliams_Main_Supplement_SetCover

open scoped BigOperators
open Classical
open LowDiameterNashWilliams.Main.Supplement

theorem solution (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    (∑ j : Fin I.sets.length, replicationCount D (x j)) ≤ replicationSize I D β ∧
    ∀ u : Fin I.n,
      D ≤ ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then replicationCount D (x j) else 0 := by
  obtain ⟨hx01, hcov, hsum⟩ := hx
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  refine ⟨?_, fun u => ?_⟩
  · have key : ((∑ j : Fin I.sets.length, replicationCount D (x j) : ℕ) : ℝ)
        ≤ D * (∑ j, x j) + 2 * I.sets.length := by
      push_cast
      have : ∀ j, ((replicationCount D (x j) : ℕ) : ℝ) ≤ D * x j + 2 := by
        intro j
        unfold replicationCount
        push_cast
        have := Nat.ceil_lt_add_one (mul_nonneg hD0 (hx01 j).1)
        linarith
      calc (∑ j, ((replicationCount D (x j) : ℕ) : ℝ)) ≤ ∑ j, (D * x j + 2) :=
            Finset.sum_le_sum fun j _ => this j
        _ = D * (∑ j, x j) + 2 * I.sets.length := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
    have h2 : (D : ℝ) * (∑ j, x j) ≤ D * β := mul_le_mul_of_nonneg_left hsum hD0
    have : ((∑ j : Fin I.sets.length, replicationCount D (x j) : ℕ) : ℝ)
        ≤ ((replicationSize I D β : ℕ) : ℝ) := by
      unfold replicationSize; push_cast at key ⊢; linarith
    exact_mod_cast this
  · have hc := hcov u
    have : (D : ℝ) ≤ ((∑ j : Fin I.sets.length,
        if u ∈ I.sets.get j then replicationCount D (x j) else 0 : ℕ) : ℝ) := by
      push_cast
      calc (D : ℝ) = D * 1 := by ring
        _ ≤ D * ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then x j else 0 :=
            mul_le_mul_of_nonneg_left hc hD0
        _ = ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then D * x j else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
            split_ifs <;> simp
        _ ≤ _ := by
            refine Finset.sum_le_sum fun j _ => ?_
            split_ifs
            · unfold replicationCount; push_cast
              have := Nat.le_ceil ((D : ℝ) * x j)
              linarith
            · exact le_refl _
    exact_mod_cast this
