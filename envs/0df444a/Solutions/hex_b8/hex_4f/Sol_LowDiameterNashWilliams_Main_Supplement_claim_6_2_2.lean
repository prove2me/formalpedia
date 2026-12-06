-- Prove2me | solution 2 for LowDiameterNashWilliams.Main.Supplement.claim_6_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:36:35.002354+00:00
-- url     : https://prove2.me/submissions/4a5b0ba8-5b27-487e-8122-e87d737bce33

import Mathlib
import Definitions.hex_f2.hex_d9.Def_LowDiameterNashWilliams_Main_Supplement_SetCover

set_option autoImplicit false

namespace LDNW62
open LowDiameterNashWilliams.Main.Supplement

lemma sum_ind_mul {n : ℕ} (S : Finset (Fin n)) (c : ℝ) :
    ∑ u : Fin n, (if u ∈ S then c else 0) = (S.card : ℝ) * c := by
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem main (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    I.n ≤ Nat.sqrt (D / 2) * β ∧ I.sets.length ≤ (Nat.sqrt (D / 2))^2 * β := by
  set B := Nat.sqrt (D / 2)
  obtain ⟨⟨_, hne, _⟩, hcard, hfreq⟩ := hI
  obtain ⟨hx01, hcov, hsum⟩ := hx
  have h1 : I.n ≤ B * β := by
    have hR : (I.n : ℝ) ≤ (B : ℝ) * β := by
      calc (I.n : ℝ) = ∑ _u : Fin I.n, (1 : ℝ) := by simp
        _ ≤ ∑ u : Fin I.n, ∑ j : Fin I.sets.length,
              (if u ∈ I.sets.get j then x j else 0) := Finset.sum_le_sum fun u _ => hcov u
        _ = ∑ j : Fin I.sets.length, ((I.sets.get j).card : ℝ) * x j := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j _ => sum_ind_mul _ _
        _ ≤ ∑ j : Fin I.sets.length, (B : ℝ) * x j := by
              apply Finset.sum_le_sum
              intro j _
              apply mul_le_mul_of_nonneg_right _ (hx01 j).1
              exact_mod_cast hcard _ (List.get_mem _ _)
        _ = (B : ℝ) * ∑ j, x j := by rw [Finset.mul_sum]
        _ ≤ (B : ℝ) * β := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    exact_mod_cast hR
  refine ⟨h1, ?_⟩
  have h2 : I.sets.length ≤ ∑ j : Fin I.sets.length, (I.sets.get j).card := by
    calc I.sets.length = ∑ _j : Fin I.sets.length, 1 := by simp
      _ ≤ ∑ j : Fin I.sets.length, (I.sets.get j).card :=
          Finset.sum_le_sum fun j _ => Finset.card_pos.2 (hne _ (List.get_mem _ _))
  have h3 : ∑ j : Fin I.sets.length, (I.sets.get j).card = ∑ u : Fin I.n, frequency I u := by
    unfold frequency
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h4 : ∑ u : Fin I.n, frequency I u ≤ I.n * B := by
    calc ∑ u : Fin I.n, frequency I u ≤ ∑ _u : Fin I.n, B := Finset.sum_le_sum fun u _ => hfreq u
      _ = I.n * B := by simp
  calc I.sets.length ≤ I.n * B := le_trans h2 (h3 ▸ h4)
    _ ≤ B * β * B := Nat.mul_le_mul_right _ h1
    _ = B ^ 2 * β := by ring

end LDNW62

open LowDiameterNashWilliams.Main.Supplement in
theorem solution (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    I.n ≤ Nat.sqrt (D / 2) * β ∧ I.sets.length ≤ (Nat.sqrt (D / 2))^2 * β :=
  LDNW62.main D β hD I hI hβ x hx

#print axioms solution
