-- Prove2me | solution 1 for UnitaryProducts.Corrector.frameLip_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:11:00.07116+00:00
-- url     : https://prove2.me/submissions/333ca8da-90c3-43de-ae8e-d4db8ccf6142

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
theorem _root_.solution {w : ℝ} (hw0 : 0 ≤ w) : 0 ≤ frameLip w :=
  tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (frameCoeff_nonneg n) (Nat.cast_nonneg n))
    (pow_nonneg hw0 (n - 1))
end UnitaryProducts.Corrector
