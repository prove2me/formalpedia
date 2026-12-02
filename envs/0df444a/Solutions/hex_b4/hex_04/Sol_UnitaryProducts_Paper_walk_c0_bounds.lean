-- Prove2me | solution 1 for UnitaryProducts.Paper.walk_c0_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:39:55.706152+00:00
-- url     : https://prove2.me/submissions/16839002-4885-4b0f-ad40-18ee054ff60e

module
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_5c.hex_91.Def_UnitaryProducts_Walks_SharpComparison
public import Theorems.hex_39.hex_d0.Thm_UnitaryProducts_Corrector_frameBound_mono
public import Theorems.hex_4c.hex_16.Thm_UnitaryProducts_Corrector_frameBound_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts
namespace UnitaryProducts.Paper
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    0 ≤ frameBound w-frameBound (w/2)/2 ∧ frameBound w-frameBound (w/2)/2 ≤ frameBound w := by
  have hh0 : 0 ≤ w/2 := div_nonneg hw0 two_pos.le
  have hmono := frameBound_mono hh0 (half_le_self hw0) hw
  have hnn := frameBound_nonneg hh0
  exact ⟨sub_nonneg.mpr ((half_le_self hnn).trans hmono), sub_le_self _ (div_nonneg hnn two_pos.le)⟩
end UnitaryProducts.Paper
