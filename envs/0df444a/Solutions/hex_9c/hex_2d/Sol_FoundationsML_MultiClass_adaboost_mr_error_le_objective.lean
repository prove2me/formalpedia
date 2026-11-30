-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mr_error_le_objective
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:20:16.835512+00:00
-- url     : https://prove2.me/submissions/bd1f6e07-a62e-4159-b4f5-2a6458346cff

import Mathlib
import Definitions.hex_5b.hex_e5.Def_FoundationsML_MultiClass_MarginFunction_v2

open FoundationsML.MultiClass

theorem solution {X : Type*} (k m N : ℕ) (hk : 2 ≤ k) (hm : 0 < m)
    (S : Fin m → X × Fin k) (h : Fin N → X × Fin k → ℝ) (α : Fin N → ℝ) :
    (1 / (m : ℝ)) * ∑ i, (if MarginFunction (fun z => ∑ j, α j * h j z) (S i).1 (S i).2 ≤ 0
      then (1 : ℝ) else 0) ≤
    (1 / (m : ℝ)) * ∑ i, ∑ l ∈ Finset.univ.erase (S i).2,
      Real.exp (-((∑ j, α j * h j ((S i).1, (S i).2)) - ∑ j, α j * h j ((S i).1, l))) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro i _
  set g : X × Fin k → ℝ := fun z => ∑ j, α j * h j z with hg
  obtain ⟨x, y⟩ := S i
  simp only
  have hnn : 0 ≤ ∑ l ∈ Finset.univ.erase y, Real.exp (-(g (x, y) - g (x, l))) :=
    Finset.sum_nonneg fun l _ => (Real.exp_pos _).le
  split_ifs with hmar
  · have hne : ({y' : Fin k | y' ≠ y} : Set (Fin k)).Nonempty := by
      by_cases hy : (y : ℕ) = 0
      · exact ⟨⟨1, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
      · exact ⟨⟨0, by omega⟩, fun e => by simp [Fin.ext_iff] at e; omega⟩
    have hmem := (hne.image (fun y' => g (x, y'))).csSup_mem
      ((Set.toFinite _).image _)
    obtain ⟨l, hl, hleq⟩ := hmem
    have hly : l ≠ y := hl
    unfold MarginFunction at hmar
    rw [← hleq] at hmar
    have h1 : 1 ≤ Real.exp (-(g (x, y) - g (x, l))) := Real.one_le_exp (by linarith)
    calc (1 : ℝ) ≤ Real.exp (-(g (x, y) - g (x, l))) := h1
      _ ≤ _ := Finset.single_le_sum (f := fun l => Real.exp (-(g (x, y) - g (x, l))))
          (fun l _ => (Real.exp_pos _).le) (Finset.mem_erase.2 ⟨hly, Finset.mem_univ _⟩)
  · exact hnn
