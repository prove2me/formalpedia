-- Prove2me | solution 1 for UnitaryProducts.Corrector.one_div_twelve_le_frameBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:52.704991+00:00
-- url     : https://prove2.me/submissions/2ede9874-4149-4d95-bee8-78835d9ed412

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_82.hex_cf.Thm_UnitaryProducts_Corrector_summable_frameBound_majorant
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg
public import Theorems.hex_43.hex_1f.Thm_UnitaryProducts_Corrector_frameCoeff_zero


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) (hw : w < 2 * π) :
    1 / 12 ≤ frameBound w := by
  have h := (summable_frameBound_majorant hw0 hw).le_tsum 0
    (fun n _ ↦ mul_nonneg (frameCoeff_nonneg n) (pow_nonneg hw0 n))
  simpa only [frameCoeff_zero, pow_zero, mul_one, frameBound] using h
end UnitaryProducts.Corrector
