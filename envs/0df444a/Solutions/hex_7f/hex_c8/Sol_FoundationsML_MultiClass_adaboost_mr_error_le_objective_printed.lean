-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_error_le_objective_printed
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:21:39.862055+00:00
-- url     : https://prove2.me/submissions/0c13d9ca-4245-4ff9-a87a-a44a569e7236

import Mathlib
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

open FoundationsML.MultiClass

theorem solution : ¬ (∀ {X : Type} (k m N : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (hN : 1 ≤ N) (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ)
    (hpm : ∀ j z, h j z = 1 ∨ h j z = -1) (α : Fin N → ℝ),
    (1 / (m : ℝ)) * ∑ i, (if MarginFunction (fun z => ∑ j, α j * h j z) (S i).1 (S i).2 ≤ 0
      then (1 : ℝ) else 0) ≤
    (1 / ((k : ℝ) - 1)) * ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l)))) := by
  intro H
  have key := H (X := Unit) 3 1 1 (by norm_num) (by norm_num) le_rfl (fun _ => ((), 0))
    (fun _ z => if z.2 = 2 then -1 else 1) (fun _ _ => by split_ifs <;> simp) (fun _ => 1)
  have hmar : MarginFunction (fun z : Unit × Fin 3 => ∑ j : Fin 1, (1 : ℝ) *
      (if z.2 = 2 then -1 else 1)) () 0 ≤ 0 := by
    unfold MarginFunction
    have hb : BddAbove ((fun y' : Fin 3 => ∑ j : Fin 1, (1 : ℝ) *
        (if ((), y').2 = 2 then -1 else 1)) '' {y' : Fin 3 | y' ≠ 0}) :=
      (Set.toFinite _).bddAbove
    have := le_csSup hb ⟨1, by decide, rfl⟩
    simp only at this ⊢
    rw [if_neg (by decide : ¬ ((1 : Fin 3) = 2))] at this
    rw [if_neg (by decide : ¬ ((0 : Fin 3) = 2))]
    simp only [Fin.sum_univ_one, mul_one] at this ⊢
    linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at key
  rw [if_pos (by simpa using hmar)] at key
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] at key
  norm_num [Fin.ext_iff] at key
  have h2 : Real.exp (-2) < 1 := by
    have := Real.exp_lt_exp.2 (show (-2:ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  linarith
