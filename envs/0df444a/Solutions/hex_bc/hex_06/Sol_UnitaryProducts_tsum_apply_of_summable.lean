-- Prove2me | solution 1 for UnitaryProducts.tsum_apply_of_summable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:16:30.53519+00:00
-- url     : https://prove2.me/submissions/16b5bb4f-4858-4c04-ab49-e20c4a5f1e2a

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
theorem _root_.solution {T : ℕ → 𝕄 →L[ℂ] 𝕄} (hT : Summable T) (E : 𝕄) :
    (∑' n, T n) E = ∑' n, (T n) E := by
  simpa using (ContinuousLinearMap.apply ℂ 𝕄 E).map_tsum hT
end UnitaryProducts
