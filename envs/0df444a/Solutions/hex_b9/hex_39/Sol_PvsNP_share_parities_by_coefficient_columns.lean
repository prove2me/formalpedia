-- Prove2me | solution 1 for PvsNP.share_parities_by_coefficient_columns
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T00:48:06.975744+00:00
-- url     : https://prove2.me/submissions/ceab78b4-88aa-4dfd-aaf4-85874020790e

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

/-- A family of parities can share the parity of all input bits whose
coefficient columns are equal. Addition in ZMod 2 is XOR. -/
theorem solution {Row Col : Type}
    [Fintype Row] [DecidableEq Row] [Fintype Col] [DecidableEq Col]
    (coefficient : Row → Col → Bool) (bit : Col → ZMod 2) (row : Row) :
    (∑ col, if coefficient row col then bit col else 0) =
      ∑ pattern : Row → Bool, if pattern row then
        ∑ col ∈ Finset.univ.filter (fun col => (fun r => coefficient r col) = pattern), bit col
      else 0 := by
  let column (col : Col) : Row → Bool := fun r => coefficient r col
  calc
    (∑ col, if coefficient row col then bit col else 0) =
        ∑ pattern : Row → Bool,
          ∑ col ∈ Finset.univ.filter (fun col => column col = pattern),
            if coefficient row col then bit col else 0 := by
      symm
      exact Finset.sum_fiberwise Finset.univ column _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro pattern _
      have inner : (∑ col ∈ Finset.univ.filter (fun col => column col = pattern),
          if coefficient row col then bit col else 0) =
          ∑ col ∈ Finset.univ.filter (fun col => column col = pattern),
            if pattern row then bit col else 0 := by
        apply Finset.sum_congr rfl
        intro col mem
        have equal := (Finset.mem_filter.mp mem).2
        have same : coefficient row col = pattern row := congrFun equal row
        rw [same]
      rw [inner]
      cases pattern row <;> simp [column]
