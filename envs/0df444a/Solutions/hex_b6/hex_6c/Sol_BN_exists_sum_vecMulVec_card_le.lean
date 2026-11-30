-- Prove2me | solution 1 for BN.exists_sum_vecMulVec_card_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:50:10.004407+00:00
-- url     : https://prove2.me/submissions/e8a8b639-b018-4d0c-b232-38016fa2f0c7

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution (q : ℕ) (p : Fin q → n → ℝ) (hp : ∀ a i, 0 ≤ p a i) :
    ∃ q' ≤ Fintype.card n * Fintype.card n, ∃ p' : Fin q' → n → ℝ,
      (∀ a i, 0 ≤ p' a i) ∧
      ∑ a, vecMulVec (p a) (p a) = ∑ a, vecMulVec (p' a) (p' a) := by
  refine Nat.strongRecOn q (motive := fun q ↦ ∀ (p : Fin q → n → ℝ),
      (∀ a i, 0 ≤ p a i) →
      ∃ q' ≤ Fintype.card n * Fintype.card n, ∃ p' : Fin q' → n → ℝ,
        (∀ a i, 0 ≤ p' a i) ∧
        ∑ a, vecMulVec (p a) (p a) = ∑ a, vecMulVec (p' a) (p' a)) ?_ p hp
  intro q ih p hp
  by_cases hq : q ≤ Fintype.card n * Fintype.card n
  · exact ⟨q, hq, p, hp, rfl⟩
  · have hqpos : 0 < q := by
      have : 0 ≤ Fintype.card n * Fintype.card n := Nat.zero_le _
      omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
    have hfr : Module.finrank ℝ (Matrix n n ℝ) = Fintype.card n * Fintype.card n := by
      rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    have hdep : ¬ LinearIndependent ℝ fun a : Fin (k + 1) ↦
        (vecMulVec (p a) (p a) : Matrix n n ℝ) := by
      intro hli
      have := hli.fintype_card_le_finrank
      simp only [Fintype.card_fin, hfr] at this
      exact hq this
    obtain ⟨g, hgsum, a_ne, hgne⟩ := Fintype.not_linearIndependent_iff.mp hdep
    let g' : Fin (k + 1) → ℝ := if ∃ a, 0 < g a then g else -g
    have hg'sum : ∑ a, g' a • vecMulVec (p a) (p a) = 0 := by
      dsimp [g']
      split_ifs
      · exact hgsum
      · simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hgsum
    have hg'pos : ∃ a, 0 < g' a := by
      dsimp [g']
      split_ifs with h
      · exact h
      · push Not at h
        exact ⟨a_ne, neg_pos.mpr (lt_of_le_of_ne (h a_ne) hgne)⟩
    obtain ⟨a0, ha0max⟩ := Finite.exists_max g'
    obtain ⟨apos, hapos⟩ := hg'pos
    have ha0pos : 0 < g' a0 := lt_of_lt_of_le hapos (ha0max apos)
    let α : ℝ := (g' a0)⁻¹
    have hα : 0 ≤ α := inv_nonneg.mpr ha0pos.le
    have hcoeff (a : Fin (k + 1)) : 0 ≤ 1 - α * g' a := by
      rw [sub_nonneg]
      calc
        α * g' a ≤ α * g' a0 := mul_le_mul_of_nonneg_left (ha0max a) hα
        _ = 1 := inv_mul_cancel₀ ha0pos.ne'
    have ha00 : 1 - α * g' a0 = 0 := by
      rw [inv_mul_cancel₀ ha0pos.ne', sub_self]
    let p' : Fin k → n → ℝ := fun i ↦
      √(1 - α * g' (a0.succAbove i)) • p (a0.succAbove i)
    have hp' : ∀ a i, 0 ≤ p' a i := fun a i ↦
      mul_nonneg (Real.sqrt_nonneg _) (hp _ _)
    have hred : ∑ a, vecMulVec (p a) (p a) = ∑ a, vecMulVec (p' a) (p' a) := by
      have hscale : ∑ a, (1 - α * g' a) • vecMulVec (p a) (p a) =
          ∑ a, vecMulVec (p a) (p a) := by
        simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
        have : ∑ a, (α * g' a) • vecMulVec (p a) (p a) =
            α • ∑ a, g' a • vecMulVec (p a) (p a) := by
          simp [mul_smul, Finset.smul_sum]
        rw [this, hg'sum, smul_zero, sub_zero]
      have hdrop : ∑ a, (1 - α * g' a) • vecMulVec (p a) (p a) =
          ∑ i : Fin k, (1 - α * g' (a0.succAbove i)) •
            vecMulVec (p (a0.succAbove i)) (p (a0.succAbove i)) := by
        rw [Fin.sum_univ_succAbove _ a0, ha00, zero_smul, zero_add]
      have hsqrt : ∀ i : Fin k,
          vecMulVec (p' i) (p' i) =
            (1 - α * g' (a0.succAbove i)) •
              vecMulVec (p (a0.succAbove i)) (p (a0.succAbove i)) := by
        intro i
        simp only [p', smul_vecMulVec, vecMulVec_smul, smul_smul]
        rw [Real.mul_self_sqrt (hcoeff _)]
      rw [← hscale, hdrop]
      exact Finset.sum_congr rfl fun i _ ↦ (hsqrt i).symm
    obtain ⟨q', hq', p'', hp'', hrec⟩ := ih k (Nat.lt_succ_self k) p' hp'
    exact ⟨q', hq', p'', hp'', hred.trans hrec⟩
end BN
