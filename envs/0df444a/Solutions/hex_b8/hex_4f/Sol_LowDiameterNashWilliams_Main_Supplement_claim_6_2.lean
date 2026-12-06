-- Prove2me | solution 1 for LowDiameterNashWilliams.Main.Supplement.claim_6_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:36:14.674673+00:00
-- url     : https://prove2.me/submissions/a4b53352-8989-4255-8197-ee6451f26d90

import Mathlib
import Definitions.hex_f2.hex_d9.Def_LowDiameterNashWilliams_Main_Supplement_SetCover

open scoped BigOperators
open Classical
open LowDiameterNashWilliams.Main.Supplement

lemma card_eq_sum_ind {n : ℕ} (S : Finset (Fin n)) :
    S.card = ∑ u : Fin n, if u ∈ S then 1 else 0 := by
  rw [Finset.sum_boole]; simp

theorem solution (D β : ℕ) (hD : 0 < D) (I : SCInstance)
    (hI : BoundedCover I (Nat.sqrt (D / 2))) (hβ : β ≤ I.sets.length)
    (x : Fin I.sets.length → ℝ) (hx : FeasibleLP I β x) :
    I.n ≤ Nat.sqrt (D / 2) * β ∧ I.sets.length ≤ (Nat.sqrt (D / 2))^2 * β := by
  obtain ⟨hx01, hcov, hsum⟩ := hx
  obtain ⟨⟨_, hne, _⟩, hcard, hfreq⟩ := hI
  set B := Nat.sqrt (D / 2)
  have hcardj : ∀ j : Fin I.sets.length, (I.sets.get j).card ≤ B :=
    fun j => hcard _ (List.get_mem _ _)
  have h1 : I.n ≤ B * β := by
    have : (I.n : ℝ) ≤ (B : ℝ) * β := by
      calc (I.n : ℝ) = ∑ _u : Fin I.n, (1 : ℝ) := by simp
        _ ≤ ∑ u : Fin I.n, ∑ j : Fin I.sets.length,
              (if u ∈ I.sets.get j then x j else 0) :=
            Finset.sum_le_sum fun u _ => hcov u
        _ = ∑ j : Fin I.sets.length, ∑ u : Fin I.n,
              (if u ∈ I.sets.get j then x j else 0) := Finset.sum_comm
        _ = ∑ j : Fin I.sets.length, ((I.sets.get j).card : ℝ) * x j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [card_eq_sum_ind (I.sets.get j)]; push_cast
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun u _ => ?_
            split_ifs <;> simp
        _ ≤ ∑ j : Fin I.sets.length, (B : ℝ) * x j :=
            Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcardj j) (hx01 j).1
        _ = B * ∑ j, x j := by rw [Finset.mul_sum]
        _ ≤ B * β := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _)
    exact_mod_cast this
  refine ⟨h1, ?_⟩
  calc I.sets.length = ∑ _j : Fin I.sets.length, 1 := by simp
    _ ≤ ∑ j : Fin I.sets.length, (I.sets.get j).card :=
        Finset.sum_le_sum fun j _ =>
          Finset.card_pos.mpr (hne _ (List.get_mem _ _))
    _ = ∑ j : Fin I.sets.length, ∑ u : Fin I.n, if u ∈ I.sets.get j then 1 else 0 :=
        Finset.sum_congr rfl fun j _ => card_eq_sum_ind _
    _ = ∑ u : Fin I.n, ∑ j : Fin I.sets.length, if u ∈ I.sets.get j then 1 else 0 :=
        Finset.sum_comm
    _ = ∑ u : Fin I.n, frequency I u := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold frequency; rw [Finset.card_filter]
    _ ≤ ∑ _u : Fin I.n, B := Finset.sum_le_sum fun u _ => hfreq u
    _ = I.n * B := by simp
    _ ≤ B * β * B := Nat.mul_le_mul_right _ h1
    _ = B ^ 2 * β := by ring
