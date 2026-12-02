-- Prove2me | solution 1 for UnitaryProducts.evolDeriv_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:18:11.03016+00:00
-- url     : https://prove2.me/submissions/0144c64a-ea16-4db1-ae1b-4003457c02d3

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
namespace UnitaryProducts
theorem _root_.solution (X E : 𝕄) :
    evolDeriv X E = -I • (evol X 1 * phiSeries (I • adL X) E) := rfl
end UnitaryProducts
