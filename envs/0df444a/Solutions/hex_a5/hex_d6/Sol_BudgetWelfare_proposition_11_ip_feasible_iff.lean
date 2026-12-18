-- Prove2me | solution 1 for BudgetWelfare.proposition_11_ip_feasible_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:50:39.965079+00:00
-- url     : https://prove2.me/submissions/f12d23f5-f73d-46cc-b042-a919ce41fdfa

import Mathlib
import Definitions.hex_48.hex_2b.Def_BudgetWelfare_IntegerProgram
import Definitions.hex_ba.hex_32.Def_BudgetWelfare_Decomposable

namespace BudgetWelfare.P11
open Finset

theorem forward {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m)
    (c : Fin n → Fin m → ℝ) (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ 1)
    (ha : (fun j => ∑ i, c i j) ∈ stdSimplex ℝ (Fin m))
    (hcon : IsContribution P (fun j => ∑ i, c i j) c) :
    ∃ x u : Fin n → Fin m → ℝ, IPFeasible P x c u := by
  obtain ⟨h1, h2, -, h4⟩ := hcon
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hinv : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hn'
  have ha1 : ∀ j, ∑ i, c i j ≤ 1 := by
    intro j
    have hsum := ha.2
    have := Finset.single_le_sum (f := fun j => ∑ i, c i j)
      (fun j _ => ha.1 j) (Finset.mem_univ j)
    simpa [hsum] using this
  refine ⟨fun i j => if 0 < c i j then 1 else 0, fun _ _ => 0, ?_⟩
  refine ⟨?_, hc, ?_, h2, ?_, ?_, ?_, ?_⟩
  · intro i j; dsimp only; split_ifs <;> simp
  · intro i j; simp
  · intro i j; dsimp only
    split_ifs with h
    · exact (h1 i j).2.trans hinv
    · exact le_of_not_gt h
  · intro i j; dsimp only
    split_ifs with h
    · have := h4 i j h; simp only at this; linarith
    · simpa using ha1 j
  · intro i j; exact Finset.sum_nonneg (fun i' _ => (hc i' j).1)
  · intro i j; exact (P i).2.1 j

theorem backward {n m : ℕ} (hn : 1 ≤ n) (P : Profile n m)
    (c : Fin n → Fin m → ℝ) (x u : Fin n → Fin m → ℝ) (h : IPFeasible P x c u) :
    (fun j => ∑ i, c i j) ∈ stdSimplex ℝ (Fin m) ∧
      IsContribution P (fun j => ∑ i, c i j) c := by
  obtain ⟨hx, hc, -, h5, h6, h7, -, -⟩ := h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨⟨fun j => Finset.sum_nonneg (fun i _ => (hc i j).1), ?_⟩, ?_, h5, fun j => rfl, ?_⟩
  · rw [Finset.sum_comm]
    simp only [h5, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro i j
    refine ⟨(hc i j).1, ?_⟩
    rw [← h5 i]
    exact Finset.single_le_sum (f := fun j => c i j) (fun j _ => (hc i j).1) (Finset.mem_univ j)
  · intro i j hpos
    have hx1 : x i j = 1 := by
      rcases hx i j with h0 | h1
      · have := h6 i j; rw [h0] at this; linarith
      · exact h1
    have := h7 i j
    rw [hx1] at this
    simp only
    linarith

end BudgetWelfare.P11

open BudgetWelfare in
theorem solution (n m : ℕ) (hn : 1 ≤ n) (hm : 2 ≤ m) (P : Profile n m)
    (c : Fin n → Fin m → ℝ) (hc : ∀ i j, 0 ≤ c i j ∧ c i j ≤ 1) :
    ((fun j => ∑ i, c i j) ∈ stdSimplex ℝ (Fin m) ∧
        IsContribution P (fun j => ∑ i, c i j) c) ↔
      ∃ x u : Fin n → Fin m → ℝ, IPFeasible P x c u := by
  constructor
  · rintro ⟨ha, hcon⟩
    exact P11.forward hn P c hc ha hcon
  · rintro ⟨x, u, h⟩
    exact P11.backward hn P c x u h
