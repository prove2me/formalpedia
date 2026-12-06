-- Prove2me | solution 2 for LowDiameterNashWilliams.Main.Supplement.claim_6_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:36:35.756498+00:00
-- url     : https://prove2.me/submissions/e5c5fc76-474f-4409-92c0-7b43a02bcd3b

import Mathlib
import Definitions.hex_f2.hex_d9.Def_LowDiameterNashWilliams_Main_Supplement_SetCover

set_option autoImplicit false

namespace LDNW61
open LowDiameterNashWilliams.Main.Supplement

theorem main (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    (∑ j : Fin I.sets.length, replicationCount D (x j)) ≤ replicationSize I D β ∧
    ∀ u : Fin I.n,
      D ≤ ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then replicationCount D (x j) else 0 := by
  obtain ⟨hx01, hcov, hsum⟩ := hx
  refine ⟨?_, ?_⟩
  · have hR : ((∑ j : Fin I.sets.length, replicationCount D (x j) : ℕ) : ℝ) ≤
        ((replicationSize I D β : ℕ) : ℝ) := by
      unfold replicationCount replicationSize
      push_cast
      calc ∑ j : Fin I.sets.length, ((⌈(D : ℝ) * x j⌉₊ : ℝ) + 1)
          ≤ ∑ j : Fin I.sets.length, ((D : ℝ) * x j + 2) := by
            apply Finset.sum_le_sum
            intro j _
            have := Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg D) (hx01 j).1)
            linarith
        _ = (D : ℝ) * ∑ j, x j + 2 * I.sets.length := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            simp [mul_comm]
        _ ≤ (D : ℝ) * β + 2 * I.sets.length := by
            have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg D)
            linarith
    exact_mod_cast hR
  · intro u
    have hR : (D : ℝ) ≤ ((∑ j : Fin I.sets.length,
        (if u ∈ I.sets.get j then replicationCount D (x j) else 0) : ℕ) : ℝ) := by
      push_cast
      calc (D : ℝ) = (D : ℝ) * 1 := by ring
        _ ≤ (D : ℝ) * ∑ j : Fin I.sets.length, (if u ∈ I.sets.get j then x j else 0) :=
            mul_le_mul_of_nonneg_left (hcov u) (Nat.cast_nonneg D)
        _ = ∑ j : Fin I.sets.length, (if u ∈ I.sets.get j then (D : ℝ) * x j else 0) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            split_ifs <;> simp
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro j _
            split_ifs
            · unfold replicationCount
              push_cast
              have := Nat.le_ceil ((D : ℝ) * x j)
              linarith
            · exact le_rfl
    exact_mod_cast hR

end LDNW61

open LowDiameterNashWilliams.Main.Supplement in
theorem solution (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    (∑ j : Fin I.sets.length, replicationCount D (x j)) ≤ replicationSize I D β ∧
    ∀ u : Fin I.n,
      D ≤ ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then replicationCount D (x j) else 0 :=
  LDNW61.main D β hD I hI hβ x hx

#print axioms solution
