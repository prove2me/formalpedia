-- Prove2me | solution 1 for HansonWright.four_mul_sum_cut_quadraticForm_eq_card_mul_offDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:00:18.244748+00:00
-- url     : https://prove2.me/submissions/e898e492-7114-4d88-b3b7-0fd0658ef621

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_e5.hex_99.Thm_HansonWright_four_mul_card_powerset_filter_mem_notMem
import Theorems.hex_12.hex_b9.Thm_HansonWright_sum_powerset_cut_indicator
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    4 * (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
      quadraticForm (cutMatrix A s) x) =
      (((Finset.univ : Finset (Fin n)).powerset).card : ℝ) *
        quadraticForm (offDiagonalMatrix A) x := by
  classical
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powerset
  have hpair : ∀ i j : Fin n,
      4 * (∑ s ∈ P, (if i ∈ s ∧ j ∉ s then A i j * x i * x j else 0)) =
        (P.card : ℝ) * ((if i = j then 0 else A i j) * x i * x j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [P]
    · have hsum :=
        sum_powerset_cut_indicator (n := n) i j (A i j * x i * x j)
      have hcount_nat :
          4 * ((P.filter (fun s => i ∈ s ∧ j ∉ s)).card) = P.card := by
        simpa [P] using four_mul_card_powerset_filter_mem_notMem (n := n) hij
      have hcount_real :
          (4 : ℝ) * ((P.filter (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) =
            (P.card : ℝ) := by
        exact_mod_cast hcount_nat
      calc
        4 * (∑ s ∈ P, (if i ∈ s ∧ j ∉ s then A i j * x i * x j else 0))
            = 4 * (((P.filter (fun s => i ∈ s ∧ j ∉ s)).card : ℝ) *
                (A i j * x i * x j)) := by
                rw [hsum]
        _ = ((4 : ℝ) * ((P.filter (fun s => i ∈ s ∧ j ∉ s)).card : ℝ)) *
              (A i j * x i * x j) := by ring
        _ = (P.card : ℝ) * (A i j * x i * x j) := by rw [hcount_real]
        _ = (P.card : ℝ) * ((if i = j then 0 else A i j) * x i * x j) := by
              simp [hij]
  calc
    4 * (∑ s ∈ P, quadraticForm (cutMatrix A s) x)
        = 4 * (∑ i, ∑ j, ∑ s ∈ P,
            (if i ∈ s ∧ j ∉ s then A i j * x i * x j else 0)) := by
            congr 1
            unfold quadraticForm cutMatrix
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro j _
            apply Finset.sum_congr rfl
            intro s _
            by_cases hs : i ∈ s ∧ j ∉ s <;> simp [hs]
    _ = ∑ i, ∑ j,
          4 * (∑ s ∈ P, (if i ∈ s ∧ j ∉ s then A i j * x i * x j else 0)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
    _ = ∑ i, ∑ j,
          (P.card : ℝ) * ((if i = j then 0 else A i j) * x i * x j) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hpair i j
    _ = (P.card : ℝ) * quadraticForm (offDiagonalMatrix A) x := by
            unfold quadraticForm offDiagonalMatrix
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [Finset.mul_sum]
end HansonWright
