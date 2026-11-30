-- Prove2me | solution 1 for ColomboGeneralK2.Odd.insertPos_insertKnot_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:39:56.528054+00:00
-- url     : https://prove2.me/submissions/7e169e76-6a95-4f39-bb91-193af4b0613e

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
import Theorems.hex_9e.hex_f5.Thm_ColomboGeneralK2_Odd_card_fin_below
import Theorems.hex_e1.hex_79.Thm_ColomboGeneralK2_Odd_insertKnot_eq_knotAt
import Theorems.hex_21.hex_3e.Thm_ColomboGeneralK2_Odd_insertPos_lt_iff
import Theorems.hex_d1.hex_59.Thm_ColomboGeneralK2_Odd_insertPos_lt_of_lt
import Theorems.hex_a8.hex_4e.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_eq
import Theorems.hex_63.hex_64.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_gt
import Theorems.hex_7f.hex_aa.Thm_ColomboGeneralK2_Odd_knotAt_insertKnot_lt
import Theorems.hex_c9.hex_b0.Thm_ColomboGeneralK2_Odd_knotAt_lt
attribute [local simp] ColomboGeneralK2.Odd.knotAt_lt



set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section
namespace ColomboGeneralK2.Odd
theorem _root_.solution {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (σ τ : ℝ) (hτσ : τ ≤ σ) :
    insertPos (insertKnot K σ) τ = insertPos K τ := by
  have hpσ : insertPos K τ ≤ insertPos K σ := by
    unfold insertPos
    refine Finset.card_le_card ?_
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ _, lt_of_lt_of_le hi.2 hτσ⟩
  have hS : (Finset.univ.filter (fun i : Fin (n + 1) => (insertKnot K σ) i < τ)) =
      Finset.univ.filter (fun i : Fin (n + 1) => (i : Nat) < insertPos K τ) := by
    ext i
    constructor
    · intro hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hvi : (insertKnot K σ) i < τ := (Finset.mem_filter.mp hi).2
      rw [insertKnot_eq_knotAt K σ i] at hvi
      by_cases h1 : (i : Nat) < insertPos K σ
      · rw [knotAt_insertKnot_lt K σ h1] at hvi
        have hin : (i : Nat) < n := lt_of_lt_of_le h1 (insertPos_le K σ)
        rw [knotAt_lt K (i : Nat) hin] at hvi
        exact (insertPos_lt_iff hK τ ⟨(i : Nat), hin⟩).mp hvi
      · by_cases h2 : (i : Nat) = insertPos K σ
        · rw [h2, knotAt_insertKnot_eq] at hvi
          exact False.elim (lt_irrefl σ (lt_of_lt_of_le hvi hτσ))
        · have h3 : insertPos K σ < (i : Nat) := by omega
          have hle : (i : Nat) ≤ n := by omega
          rw [knotAt_insertKnot_gt K σ h3 hle] at hvi
          have hin : (i : Nat) - 1 < n := by omega
          rw [knotAt_lt K ((i : Nat) - 1) hin] at hvi
          have hiτ : (i : Nat) - 1 < insertPos K τ :=
            (insertPos_lt_iff hK τ ⟨(i : Nat) - 1, hin⟩).mp hvi
          have hi' : (i : Nat) < insertPos K τ + 1 :=
            (Nat.sub_lt_iff_lt_add (by omega : 1 ≤ (i : Nat))).mp hiτ
          omega
    · intro hi
      have hiτ : (i : Nat) < insertPos K τ := (Finset.mem_filter.mp hi).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      by_cases h1 : (i : Nat) < insertPos K σ
      · have hin : (i : Nat) < n := lt_of_lt_of_le h1 (insertPos_le K σ)
        have hKτ : K ⟨(i : Nat), hin⟩ < τ := insertPos_lt_of_lt hK τ hiτ
        rw [insertKnot_eq_knotAt K σ i, knotAt_insertKnot_lt K σ h1, knotAt_lt K (i : Nat) hin]
        exact hKτ
      · by_cases h2 : (i : Nat) = insertPos K σ
        · have hfalse : False := by omega
          exact False.elim hfalse
        · have h3 : insertPos K σ < (i : Nat) := by omega
          have hle : (i : Nat) ≤ n := by omega
          have hin : (i : Nat) - 1 < n := by omega
          have hi1 : (i : Nat) - 1 < insertPos K τ := by
            rw [Nat.sub_lt_iff_lt_add (by omega : 1 ≤ (i : Nat))]
            omega
          have hKτ : K ⟨(i : Nat) - 1, hin⟩ < τ := insertPos_lt_of_lt hK τ hi1
          rw [insertKnot_eq_knotAt K σ i, knotAt_insertKnot_gt K σ h3 hle,
            knotAt_lt K ((i : Nat) - 1) hin]
          exact hKτ
  unfold insertPos
  rw [hS]
  exact card_fin_below (n + 1) (insertPos K τ) (by
    have hp := insertPos_le K τ
    omega)
end ColomboGeneralK2.Odd
