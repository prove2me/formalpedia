-- Prove2me | solution 2 for UnitaryProducts.evolDeriv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:49.469106+00:00
-- url     : https://prove2.me/submissions/97c832cc-024c-49e3-a87f-ecd81ccffdff

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
theorem solution (X E : 𝕄) :
    evolDeriv X E = -I • (evol X 1 * phiSeries (I • adL X) E) := by 
  rfl
