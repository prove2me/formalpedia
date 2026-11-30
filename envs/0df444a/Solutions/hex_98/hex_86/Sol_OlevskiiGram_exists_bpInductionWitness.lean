-- Prove2me | solution 1 for OlevskiiGram.exists_bpInductionWitness
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:07:47.027376+00:00
-- url     : https://prove2.me/submissions/ba38ab79-6f49-4d0f-9781-af79a2339577

import Definitions.hex_1a.hex_02.Def_Lean_Code_RealConvex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Analysis.Matrix.PosDef
import Definitions.hex_7f.hex_58.Def_Lean_Code_BallProdromou
import Theorems.hex_60.hex_1a.Thm_OlevskiiGram_exists_bpPhiMaximizer
import Theorems.hex_d3.hex_12.Thm_OlevskiiGram_realDot_self_fin_eq_sum_univ
import Theorems.hex_72.hex_be.Thm_OlevskiiGram_extendByZero_castSucc
import Theorems.hex_1a.hex_86.Thm_OlevskiiGram_extendByZero_last
import Theorems.hex_0a.hex_58.Thm_OlevskiiGram_parseval_dropLastConstraints
import Theorems.hex_fc.hex_14.Thm_OlevskiiGram_bpPhi_maximizer_comparison_dropLast_sum
import Theorems.hex_74.hex_06.Thm_OlevskiiGram_bp_induction_step_fin
attribute [local simp] OlevskiiGram.extendByZero_castSucc
attribute [local simp] OlevskiiGram.extendByZero_last

set_option autoImplicit true
noncomputable section
open scoped BigOperators
open Set
open OlevskiiGram
namespace OlevskiiGram
theorem _root_.solution
    {ι : Type*} [Fintype ι] (m : ℕ)
    (u : ι → Fin (m + 1) → ℝ)
    (hparseval : ∀ x : Fin (m + 1) → ℝ, ∀ i,
      (∑ j, realDot x (u j) * u j i) = x i)
    (s : ℕ → ℝ)
    (hanti : ∀ {i k : ℕ}, i ≤ k → s k ≤ s i) :
    ∃ w : Fin (m + 1) → ℝ,
      w ∈ constraintPolytope u ∧
      (∑ i : Fin (m + 1), (s i - s (m + 1))) ≤
        ∑ i : Fin (m + 1), (s i - s (m + 1)) * w i ^ 2 := by
  classical
  induction m with
  | zero =>
      have hmono0 : ∀ i : ℕ, i < 0 → s 0 ≤ s i := by
        intro i hi
        exact False.elim (Nat.not_lt_zero i hi)
      rcases exists_bpPhiMaximizer u hparseval s hmono0 with
        ⟨w, hwpoly, _hwmax, _hwactive, hnorm⟩
      refine ⟨w, hwpoly, ?_⟩
      have hnormsum : (((0 : ℕ) : ℝ) + 1) ≤ ∑ i : Fin (0 + 1), w i ^ 2 := by
        simpa [realDot_self_fin_eq_sum_univ] using hnorm
      have hgap : 0 ≤ s 0 - s 1 := sub_nonneg.mpr (hanti (Nat.zero_le 1))
      have hmaxEmpty :
          (∑ i : Fin 0, (s i - s 0) * (fun _ : Fin 0 => (0 : ℝ)) i ^ 2) ≤
            ∑ i : Fin 0, (s i - s 0) * w i.castSucc ^ 2 := by
        simp
      have hprevEmpty :
          (∑ i : Fin 0, (s i - s 0)) ≤
            ∑ i : Fin 0, (s i - s 0) * (fun _ : Fin 0 => (0 : ℝ)) i ^ 2 := by
        simp
      simpa using
        bp_induction_step_fin s (fun _ : Fin 0 => (0 : ℝ)) w
          hmaxEmpty hprevEmpty hnormsum hgap
  | succ m ih =>
      have hprevParseval :
          ∀ x : Fin (m + 1) → ℝ, ∀ i,
            (∑ j, realDot x (dropLastConstraints u j) *
              dropLastConstraints u j i) = x i :=
        parseval_dropLastConstraints u hparseval
      rcases ih (dropLastConstraints u) hprevParseval with
        ⟨wPrev, hwPrevPoly, hprev⟩
      have hmono : ∀ i : ℕ, i < m + 1 → s (m + 1) ≤ s i := by
        intro i hi
        exact hanti (Nat.le_of_lt hi)
      rcases exists_bpPhiMaximizer u hparseval s hmono with
        ⟨wCur, hwCurPoly, hwCurMax, _hwCurActive, hCurNorm⟩
      refine ⟨wCur, hwCurPoly, ?_⟩
      have hmaxsum :
          (∑ i : Fin (m + 1), (s i - s (m + 1)) * wPrev i ^ 2) ≤
            ∑ i : Fin (m + 1),
              (s i - s (m + 1)) * wCur i.castSucc ^ 2 :=
        bpPhi_maximizer_comparison_dropLast_sum u s
          (wCur := wCur) (wPrev := wPrev) hwCurMax hwPrevPoly
      have hnormsum :
          (((m + 1 : ℕ) : ℝ) + 1) ≤
            ∑ i : Fin ((m + 1) + 1), wCur i ^ 2 := by
        simpa [realDot_self_fin_eq_sum_univ] using hCurNorm
      have hgap : 0 ≤ s (m + 1) - s ((m + 1) + 1) :=
        sub_nonneg.mpr (hanti (Nat.le_succ (m + 1)))
      simpa [Nat.succ_eq_add_one, add_assoc] using
        bp_induction_step_fin s wPrev wCur hmaxsum hprev hnormsum hgap
end OlevskiiGram
