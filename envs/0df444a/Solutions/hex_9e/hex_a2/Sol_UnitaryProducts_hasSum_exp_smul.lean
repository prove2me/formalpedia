-- Prove2me | solution 1 for UnitaryProducts.hasSum_exp_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:02.900164+00:00
-- url     : https://prove2.me/submissions/fb2b46dc-4b68-4e98-9508-bfca3c504533

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (X : 𝕄) (z : ℂ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * z ^ n) • X ^ n) (exp (z • X)) := by
  simpa [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • X)
end UnitaryProducts
