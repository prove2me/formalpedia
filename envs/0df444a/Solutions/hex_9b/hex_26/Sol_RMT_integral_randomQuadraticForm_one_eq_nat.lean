-- Prove2me | solution 1 for RMT.integral_randomQuadraticForm_one_eq_nat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:58:53.168374+00:00
-- url     : https://prove2.me/submissions/6f3f3c18-074d-4c81-9601-3666cecce5bc

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_37.hex_81.Def_SLT_RMT_Basic
import Theorems.hex_fa.hex_1d.Thm_RMT_randomMatrix_apply
import Theorems.hex_b6.hex_f8.Thm_RMT_quadraticForm_one_eq_sum_sq
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.subtypeMask_apply


attribute [local simp] RMT.randomMatrix_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators NNReal Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
namespace RMT
theorem _root_.solution {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_sq_int : ∀ i, Integrable (fun ω => X i ω ^ 2) μ)
    (hsecond : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = 1) :
    ∫ ω, HansonWright.randomQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) X ω ∂μ =
      (n : ℝ) := by
  have hfun :
      (fun ω => HansonWright.randomQuadraticForm (1 : Matrix (Fin n) (Fin n) ℝ) X ω) =
        fun ω => ∑ i, X i ω ^ 2 := by
    funext ω
    rw [HansonWright.randomQuadraticForm, quadraticForm_one_eq_sum_sq]
  rw [hfun]
  calc
    ∫ ω, ∑ i, X i ω ^ 2 ∂μ = ∑ i, ∫ ω, X i ω ^ 2 ∂μ := by
      rw [integral_finsetSum]
      intro i _
      exact hX_sq_int i
    _ = ∑ _i : Fin n, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hsecond i
    _ = (n : ℝ) := by simp
end RMT
