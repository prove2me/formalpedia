-- Prove2me | solution 1 for UnitaryProducts.Corrector.summable_frameBound_majorant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:06:55.862197+00:00
-- url     : https://prove2.me/submissions/af7d3ebc-bdb6-492d-bd94-be4697e952e1

module
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Theorems.hex_f5.hex_b3.Thm_UnitaryProducts_Corrector_summable_frameCoeff_power


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator
open Real
noncomputable section
open UnitaryProducts UnitaryProducts.Corrector
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.Corrector
theorem _root_.solution {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 2 * π) :
    Summable (fun n : ℕ ↦ frameCoeff n * x ^ n) :=
  summable_frameCoeff_power ((abs_of_nonneg hx0).trans_lt hx)
end UnitaryProducts.Corrector
