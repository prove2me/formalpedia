-- Prove2me | solution 2 for BSLambda.LLL.radiusTwoConst_eq_nine_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:51:33.308951+00:00
-- url     : https://prove2.me/submissions/40b86ea3-b030-4cea-bb0b-3e5a2ed7d1a5

module
public import Definitions.hex_6b.hex_95.Def_LeanPool_BlockSpectralSensitivity_LLL_Asymmetric
public import Definitions.hex_3a.hex_ec.Def_LeanPool_BlockSpectralSensitivity_Construction_Basic
public import Definitions.hex_e0.hex_50.Def_LeanPool_BlockSpectralSensitivity_Numerics_Binomial
public import Definitions.hex_ed.hex_c3.Def_LeanPool_BlockSpectralSensitivity_LLL_Obstruction
set_option autoImplicit true
@[expose] public section
public section
open BSLambda
open BSLambda.LLL
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {r : ℕ}
theorem solution : radiusTwoConst = 9 * radiusTwoOwnerConst := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
