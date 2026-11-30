-- Prove2me | solution 1 for N4Code.classI_count1_duplicate_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:11.507308+00:00
-- url     : https://prove2.me/submissions/982add5c-5871-46fe-bd32-d48a973287c0

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_bf.hex_62.Thm_N4Code_count56_zero_of_row01_eq
import Theorems.hex_f0.hex_65.Thm_N4Code_count36_zero_of_row02_eq
import Theorems.hex_ed.hex_8e.Thm_N4Code_count35_zero_of_row12_eq
import Theorems.hex_fd.hex_27.Thm_N4Code_row03_ne_of_types1356
import Theorems.hex_99.hex_98.Thm_N4Code_row13_ne_of_types1356
import Theorems.hex_a9.hex_20.Thm_N4Code_row23_ne_of_types1356
import Theorems.hex_71.hex_a8.Thm_N4Code_classI_hyps


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} {C : Code n} (h : ClassI C) (h1 : count C 1 = 1)
    (hnd : ¬ DistinctRows C) :
    (count C 5 = 0 ∧ count C 6 = 0) ∨ (count C 3 = 0 ∧ count C 6 = 0) ∨
      (count C 3 = 0 ∧ count C 5 = 0) := by
  rcases classI_hyps C h with ⟨htypes, _hpar35, _hpar36, _hpar53, _htotal⟩
  have h1ge : 1 ≤ count C 1 := by rw [h1]
  have hnd' : ∃ i j : Fin 4, i ≠ j ∧ row C i = row C j := by
    by_contra hnot
    apply hnd
    intro i j hij
    by_contra hne
    exact hnot ⟨i, j, hij, hne⟩
  rcases hnd' with ⟨i, j, hij, hrow⟩
  have hfin0 : row C (0 : Fin 4) = row0 C := by
    rw [show (0 : Fin 4) = (⟨0, by decide⟩ : Fin 4) from by exact Fin.ext rfl]
    rfl
  have hfin1 : row C (1 : Fin 4) = row1 C := by
    rw [show (1 : Fin 4) = (⟨1, by decide⟩ : Fin 4) from by exact Fin.ext rfl]
    rfl
  have hfin2 : row C (2 : Fin 4) = row2 C := by
    rw [show (2 : Fin 4) = (⟨2, by decide⟩ : Fin 4) from by exact Fin.ext rfl]
    rfl
  have hfin3 : row C (3 : Fin 4) = row3 C := by
    rw [show (3 : Fin 4) = (⟨3, by decide⟩ : Fin 4) from by exact Fin.ext rfl]
    rfl
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · simp at hrow
    rw [hfin0, hfin1] at hrow
    exact Or.inl (count56_zero_of_row01_eq C htypes hrow)
  · simp at hrow
    rw [hfin0, hfin2] at hrow
    exact Or.inr (Or.inl (count36_zero_of_row02_eq C htypes hrow))
  · simp at hrow
    rw [hfin0, hfin3] at hrow
    exact (row03_ne_of_types1356 C htypes h1ge hrow).elim
  · simp at hrow
    rw [hfin1, hfin0] at hrow
    exact Or.inl (count56_zero_of_row01_eq C htypes hrow.symm)
  · exact (hij rfl).elim
  · simp at hrow
    rw [hfin1, hfin2] at hrow
    exact Or.inr (Or.inr (count35_zero_of_row12_eq C htypes hrow))
  · simp at hrow
    rw [hfin1, hfin3] at hrow
    exact (row13_ne_of_types1356 C htypes h1ge hrow).elim
  · simp at hrow
    rw [hfin2, hfin0] at hrow
    exact Or.inr (Or.inl (count36_zero_of_row02_eq C htypes hrow.symm))
  · simp at hrow
    rw [hfin2, hfin1] at hrow
    exact Or.inr (Or.inr (count35_zero_of_row12_eq C htypes hrow.symm))
  · exact (hij rfl).elim
  · simp at hrow
    rw [hfin2, hfin3] at hrow
    exact (row23_ne_of_types1356 C htypes h1ge hrow).elim
  · simp at hrow
    rw [hfin3, hfin0] at hrow
    exact (row03_ne_of_types1356 C htypes h1ge hrow.symm).elim
  · simp at hrow
    rw [hfin3, hfin1] at hrow
    exact (row13_ne_of_types1356 C htypes h1ge hrow.symm).elim
  · simp at hrow
    rw [hfin3, hfin2] at hrow
    exact (row23_ne_of_types1356 C htypes h1ge hrow.symm).elim
  · exact (hij rfl).elim
end N4Code
