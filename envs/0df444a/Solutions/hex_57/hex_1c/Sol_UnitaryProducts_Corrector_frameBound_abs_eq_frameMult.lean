-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_abs_eq_frameMult
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:12:09.286403+00:00
-- url     : https://prove2.me/submissions/5f21673c-3fcb-4fbf-90b6-924827f6898a

module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Theorems.hex_93.hex_53.Thm_UnitaryProducts_Corrector_frameBound_zero
public import Theorems.hex_3b.hex_f5.Thm_UnitaryProducts_Corrector_frameBound_eq_closedForm


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx : |x| < 2 * π) :
    frameBound |x| = frameMult x := by
  unfold frameMult
  split_ifs with h0
  · rw [h0, abs_zero, frameBound_zero]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · rw [abs_of_neg hneg] at hx ⊢
      rw [frameBound_eq_closedForm (by linarith) hx, neg_div, Real.cot_eq_cos_div_sin,
        Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]
      ring
    · rw [abs_of_pos hpos] at hx ⊢
      exact frameBound_eq_closedForm hpos hx
end UnitaryProducts.Corrector
