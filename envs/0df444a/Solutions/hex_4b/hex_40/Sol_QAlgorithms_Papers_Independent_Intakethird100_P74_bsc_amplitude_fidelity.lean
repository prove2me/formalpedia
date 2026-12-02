-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P74.bsc_amplitude_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:59:11.425372+00:00
-- url     : https://prove2.me/submissions/27c2860f-b046-4760-8bc7-6ee5b3e80ede

import Definitions.hex_a5.hex_63.Def_QAlgorithms_Papers_Independent_Intakethird100_P74
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 2000
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder

open QAlgorithms QAlgorithms.Papers.Independent.Intakethird100.P74

private theorem broad_sqrt_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x : I → ℝ) (hx : ∀ i, 0 ≤ x i) :
    cfc Real.sqrt (Matrix.diagonal (fun i => (x i : ℂ))) =
      Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) := by
  let M : Matrix I I ℂ := Matrix.diagonal (fun i => (x i : ℂ))
  let A : Matrix I I ℂ := Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ))
  have hM : 0 ≤ M := (Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (x i : ℂ)
    exact Complex.zero_le_real.mpr (hx i))).nonneg
  have hA : 0 ≤ A := (Matrix.PosSemidef.diagonal (fun i => by
    change (0 : ℂ) ≤ (Real.sqrt (x i) : ℂ)
    exact Complex.zero_le_real.mpr (Real.sqrt_nonneg _))).nonneg
  have hAA : A * A = M := by
    simp only [A, M, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hx i)]
  have hbridge : CFC.sqrt M = cfc Real.sqrt M := by
    rw [CFC.sqrt_eq_real_sqrt M hM]
    exact cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)
  change cfc Real.sqrt M = A
  rw [← hbridge]
  exact CFC.sqrt_unique hAA hA

private theorem broad_rootFidelity_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (x y : I → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    rootFidelity (Matrix.diagonal (fun i => (x i : ℂ)))
      (Matrix.diagonal (fun i => (y i : ℂ))) = ∑ i, Real.sqrt (x i * y i) := by
  unfold rootFidelity
  rw [broad_sqrt_diagonal x hx]
  have hm : Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) *
      Matrix.diagonal (fun i => (y i : ℂ)) *
      Matrix.diagonal (fun i => (Real.sqrt (x i) : ℂ)) =
      Matrix.diagonal (fun i => ((x i * y i : ℝ) : ℂ)) := by
    simp only [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [← Complex.ofReal_mul]
    congr 1
    calc
      Real.sqrt (x i) * y i * Real.sqrt (x i) =
        (Real.sqrt (x i) * Real.sqrt (x i)) * y i := by ring
      _ = x i * y i := by rw [Real.mul_self_sqrt (hx i)]
  rw [hm, broad_sqrt_diagonal _ (fun i => mul_nonneg (hx i) (hy i))]
  simp [Matrix.trace_diagonal, Complex.re_sum]

theorem solution (pB : ℝ) (hp0 : 0 ≤ pB) (hp1 : pB ≤ 1) :
    rootFidelity (bscOutput pB false) (bscOutput pB true) =
      2 * Real.sqrt (pB * (1 - pB)) := by
  change rootFidelity (Matrix.diagonal (fun i => (bscProbability pB false i : ℂ)))
    (Matrix.diagonal (fun i => (bscProbability pB true i : ℂ))) = _
  rw [broad_rootFidelity_diagonal]
  · simp only [Fintype.sum_bool, bscProbability, Bool.false_eq_true, Bool.true_eq_false,
      ↓reduceIte, mul_comm (1 - pB) pB]
    ring
  · intro i
    unfold bscProbability
    split_ifs <;> first | exact hp0 | exact sub_nonneg.mpr hp1
  · intro i
    unfold bscProbability
    split_ifs <;> first | exact hp0 | exact sub_nonneg.mpr hp1

