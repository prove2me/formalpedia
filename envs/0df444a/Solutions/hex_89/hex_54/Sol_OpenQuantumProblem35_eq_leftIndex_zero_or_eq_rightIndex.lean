-- Prove2me | solution 1 for OpenQuantumProblem35.eq_leftIndex_zero_or_eq_rightIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-25T23:06:37.436046+00:00
-- url     : https://prove2.me/submissions/442bc0e0-65aa-48c0-a11d-4cca2102fb92

module
public import Mathlib
public import Definitions.hex_86.hex_2a.Def_AME125_Defs
public import Theorems.hex_85.hex_49.Thm_OpenQuantumProblem35_mkStateVector_apply
public import Theorems.hex_f9.hex_12.Thm_OpenQuantumProblem35_permuteState_apply
public import Theorems.hex_c7.hex_59.Thm_OpenQuantumProblem35_combineFirst_leftIndex
public import Theorems.hex_0f.hex_01.Thm_OpenQuantumProblem35_combineFirst_rightIndex
public import Theorems.hex_c1.hex_b1.Thm_OpenQuantumProblem35_card_config
public import Theorems.hex_65.hex_8d.Thm_OpenQuantumProblem35_diagonalState_apply
attribute [local simp] OpenQuantumProblem35.mkStateVector_apply
attribute [local simp] OpenQuantumProblem35.permuteState_apply
attribute [local simp] OpenQuantumProblem35.combineFirst_leftIndex
attribute [local simp] OpenQuantumProblem35.combineFirst_rightIndex
attribute [local simp] OpenQuantumProblem35.card_config
attribute [local simp] OpenQuantumProblem35.diagonalState_apply

set_option autoImplicit false
@[expose] public section
public section
open scoped BigOperators
open OpenQuantumProblem35
namespace OpenQuantumProblem35
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    i = leftIndex (m := 1) (n := n) hn 0 ∨
      ∃ j : Fin (n - 1), i = rightIndex (m := 1) (n := n) hn j := by
  by_cases hi : i.1 = 0
  · left
    apply Fin.eq_of_val_eq
    simpa [leftIndex] using hi
  · right
    refine ⟨⟨i.1 - 1, by omega⟩, ?_⟩
    apply Fin.eq_of_val_eq
    simp [rightIndex]
    omega
end OpenQuantumProblem35
