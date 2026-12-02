-- Prove2me | solution 1 for UnitaryProducts.norm_I_smul_adL_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T15:22:56.132367+00:00
-- url     : https://prove2.me/submissions/a6c0ab06-5a2b-4b7f-b853-f2c0fef408af

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Theorems.hex_f4.hex_1a.Thm_UnitaryProducts_norm_adL_apply_le

set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts
theorem _root_.solution (H : 𝕄) (c : ℂ) : ‖I • adL H‖ ≤ 2 * ‖H - c • 1‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun E ↦ by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Complex.norm_I, one_mul]
    exact norm_adL_apply_le H E c
end UnitaryProducts
