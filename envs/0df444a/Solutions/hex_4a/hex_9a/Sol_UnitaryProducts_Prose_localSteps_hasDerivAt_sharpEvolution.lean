-- Prove2me | solution 1 for UnitaryProducts.Prose.localSteps_hasDerivAt_sharpEvolution
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:28:10.70818+00:00
-- url     : https://prove2.me/submissions/f6dd3913-ad97-4cc0-a821-e40d31e1ae41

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
public import Theorems.hex_5f.hex_d2.Thm_UnitaryProducts_hasDerivAt_evol


set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
open UnitaryProducts.Paper
namespace UnitaryProducts.Prose
theorem _root_.solution {T : ℝ} (hT : T ≠ 0) (t : ℝ) :
    HasDerivAt (fun t ↦ UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (t ^ 3 / (3 * T ^ 2)))
      (-I • (sharpFamily (t / T) *
        UnitaryProducts.evol (Matrix.diagonal ![(1 : ℂ), -1]) (t ^ 3 / (3 * T ^ 2)))) t := by
  have hφ : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * T ^ 2)) ((t / T) ^ 2) t := by
    refine ((hasDerivAt_pow 3 t).div_const (3 * T ^ 2)).congr_deriv ?_
    field_simp
    ring
  refine (((UnitaryProducts.hasDerivAt_evol (Matrix.diagonal ![(1 : ℂ), -1])
    (t ^ 3 / (3 * T ^ 2))).scomp t hφ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  symm
  rw [sharpFamily, smul_mul_assoc, smul_mul_assoc, smul_comm]
end UnitaryProducts.Prose
