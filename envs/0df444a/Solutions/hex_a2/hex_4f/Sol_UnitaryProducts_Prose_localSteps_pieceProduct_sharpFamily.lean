-- Prove2me | solution 1 for UnitaryProducts.Prose.localSteps_pieceProduct_sharpFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:30:00.579608+00:00
-- url     : https://prove2.me/submissions/5fe27bff-c97b-40fe-903d-b6658acc3912

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_97.hex_11.Def_UnitaryProducts_Approximation_EntryRounding
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Theorems.hex_a2.hex_9f.Thm_UnitaryProducts_Prose_localSteps_evol_smul_sharp
public import Theorems.hex_13.hex_71.Thm_UnitaryProducts_evol_add
public import Theorems.hex_3a.hex_90.Thm_UnitaryProducts_evol_zero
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
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
namespace UnitaryProducts.Prose
theorem _root_.solution (T : ℝ) (N n : ℕ) :
    UnitaryProducts.pieceProduct (fun _ ↦ 1) (fun j ↦ (T / N) • sharpFamily (j / N)) n =
      UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1])
        (∑ j ∈ Finset.range n, T / N * ((j : ℝ) / N) ^ 2) := by
  induction n with
  | zero => simp [UnitaryProducts.pieceProduct, UnitaryProducts.evol_zero]
  | succ n ih =>
    rw [UnitaryProducts.pieceProduct, ih, Finset.sum_range_succ, add_comm,
      UnitaryProducts.evol_add, sharpFamily, smul_smul, localSteps_evol_smul_sharp, one_mul]
end UnitaryProducts.Prose
