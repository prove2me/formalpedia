-- Prove2me | solution 1 for DeciSigma1.Holes.Periodic.floor_edit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:59:27.603437+00:00
-- url     : https://prove2.me/submissions/80e52d84-b081-42e1-a840-85c3241d019c

module
public import Mathlib.Tactic.Positivity.Basic
public import Definitions.hex_3d.hex_b9.Def_LeanPool_DeciSigma1_Arithmetic_DifferenceConstraints
public import Definitions.hex_66.hex_90.Def_LeanPool_DeciSigma1_Arithmetic_FinitePaths
public import Definitions.hex_2b.hex_aa.Def_LeanPool_DeciSigma1_Holes_Periodic_Deletion
public import Mathlib.Order.Nat
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Linarith
public import Definitions.hex_6d.hex_8f.Def_LeanPool_DeciSigma1_Holes_Periodic_Bound
public import Theorems.hex_b1.hex_3e.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_cons_cons
public import Theorems.hex_42.hex_ee.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_nil
public import Theorems.hex_1c.hex_74.Thm_DeciSigma1_Arithmetic_DifferenceSystem_weight_singleton
public import Theorems.hex_27.hex_f6.Thm_DeciSigma1_Automata_mem_wordsUpTo
public import Theorems.hex_5a.hex_30.Thm_DeciSigma1_Words_Ray_length_suffixBeforeOnset
public import Theorems.hex_57.hex_c5.Thm_DeciSigma1_Words_deletePositions_empty
public import Theorems.hex_3b.hex_35.Thm_DeciSigma1_Words_deletePositions_nil
public import Theorems.hex_b4.hex_6c.Thm_DeciSigma1_Words_greatestPreimage_empty
public import Theorems.hex_e5.hex_38.Thm_DeciSigma1_Words_retainedCount_empty
public import Theorems.hex_c1.hex_80.Thm_DeciSigma1_Words_retainedCount_greatestPreimage
public import Theorems.hex_a4.hex_0c.Thm_DeciSigma1_Words_retainedCount_zero
public import Theorems.hex_df.hex_a5.Thm_DeciSigma1_runFrom_cons
public import Theorems.hex_74.hex_05.Thm_DeciSigma1_runFrom_nil
public import Theorems.hex_b9.hex_a1.Thm_DeciSigma1_runFrom_snoc
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_cons_cons
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_nil
attribute [local simp] DeciSigma1.Arithmetic.DifferenceSystem.weight_singleton
attribute [local simp] DeciSigma1.Automata.mem_wordsUpTo
attribute [local simp] DeciSigma1.Words.Ray.length_suffixBeforeOnset
attribute [local simp] DeciSigma1.Words.deletePositions_empty
attribute [local simp] DeciSigma1.Words.deletePositions_nil
attribute [local simp] DeciSigma1.Words.greatestPreimage_empty
attribute [local simp] DeciSigma1.Words.retainedCount_empty
attribute [local simp] DeciSigma1.Words.retainedCount_greatestPreimage
attribute [local simp] DeciSigma1.Words.retainedCount_zero
attribute [local simp] DeciSigma1.runFrom_cons
attribute [local simp] DeciSigma1.runFrom_nil
attribute [local simp] DeciSigma1.runFrom_snoc



set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Periodic
open DeciSigma1.Arithmetic DeciSigma1.Words
variable {α : Type} [DecidableEq α] {k : ℕ} {W : Fin k → List α} {ρ : List α}
namespace DeciSigma1.Holes.Periodic
theorem _root_.solution {L F M : ℕ} {z : ℤ}
    (hz : -(((L - F) / M : ℕ) : ℤ) ≤ z) (hz0 : z ≤ 0) :
    M * (-z).toNat ≤ L ∧ (L < F → (-z).toNat = 0) ∧
      ((-z).toNat ≠ 0 → F + M * (-z).toNat ≤ L) := by
  have hq : (-z).toNat ≤ (L - F) / M := by omega
  have hmul := Nat.mul_le_mul_left M hq
  have hdiv := Nat.mul_div_le (L - F) M
  rw [Nat.mul_comm M] at hmul
  have hbound : M * (-z).toNat ≤ L - F := by nlinarith
  refine ⟨by omega, ?_, ?_⟩
  · intro hL
    have : L - F = 0 := by omega
    simp only [this, Nat.zero_div] at hq
    omega
  · intro hn
    by_cases hL : L < F
    · have : L - F = 0 := by omega
      simp only [this, Nat.zero_div] at hq
      omega
    · omega
end DeciSigma1.Holes.Periodic
