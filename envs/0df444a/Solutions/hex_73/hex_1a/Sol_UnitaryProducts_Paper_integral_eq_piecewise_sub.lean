-- Prove2me | solution 1 for UnitaryProducts.Paper.integral_eq_piecewise_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:43.56113+00:00
-- url     : https://prove2.me/submissions/7bb6ab83-74f9-45c9-a5a4-a75dd1ff6db8

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5b.hex_25.Def_UnitaryProducts_Evolution_RegulatedComparison
public import Theorems.hex_57.hex_4c.Thm_UnitaryProducts_Paper_sum_piece_sub
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real MeasureTheory Matrix Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (m : ℕ) (p : ℕ → ℝ) (hp : Monotone p)
    (F : ℕ → ℝ → E) (f : ℝ → E) (S : Set ℝ) (hS : S.Countable)
    (hc : ∀ j ≤ m, ContinuousOn (F j) (Icc (p j) (p (j + 1))))
    (hd : ∀ j ≤ m, ∀ t ∈ Ioo (p j) (p (j + 1)), t ∉ S → HasDerivAt (F j) (f t) t)
    (hi : IntervalIntegrable f volume (p 0) (p (m + 1))) :
    (∫ t in p 0..p (m + 1), f t) = F m (p (m + 1)) - F 0 (p 0) -
      ∑ j ∈ Finset.range m, (F (j + 1) (p (j + 1)) - F j (p (j + 1))) := by
  have hj (j : ℕ) (h : j < m + 1) : IntervalIntegrable f volume (p j) (p (j + 1)) :=
    hi.mono_set (uIcc_subset_uIcc (hp.mapsTo_uIcc (by simpa using h.le))
      (hp.mapsTo_uIcc (by simpa using Nat.succ_le_of_lt h)))
  rw [← intervalIntegral.sum_integral_adjacent_intervals hj,
    ← sum_piece_sub (fun j ↦ F j (p j)) (fun j ↦ F j (p (j + 1))) m]
  refine Finset.sum_congr rfl fun j hj' ↦ ?_
  have h : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
  exact integral_eq_of_hasDerivAt_off_countable_of_le _ _ (hp (Nat.le_succ _)) hS
    (hc j h) (fun t ht ↦ hd j h t ht.1 ht.2) (hj j (by omega))
end UnitaryProducts.Paper
