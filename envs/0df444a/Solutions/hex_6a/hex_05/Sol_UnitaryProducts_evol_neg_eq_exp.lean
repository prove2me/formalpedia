-- Prove2me | solution 1 for UnitaryProducts.evol_neg_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:15:49.267193+00:00
-- url     : https://prove2.me/submissions/94af6368-808c-4eb5-bb0a-961e05363088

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
theorem _root_.solution (H : 𝕄) (τ : ℝ) : evol H (-τ) = exp ((τ : ℂ) • (I • H)) := by
  rw [evol, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, smul_smul]
  norm_num
end UnitaryProducts
