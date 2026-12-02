-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:20:52.189814+00:00
-- url     : https://prove2.me/submissions/eeb8fc58-cba1-4b9a-b307-3ce23314d5ed

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_93.hex_fa.Thm_UnitaryProducts_Corrector_frameCoeff_nonneg


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ frameBound w :=
  tsum_nonneg fun n ↦ mul_nonneg (frameCoeff_nonneg n) (pow_nonneg hw0 n)
end UnitaryProducts.Corrector
