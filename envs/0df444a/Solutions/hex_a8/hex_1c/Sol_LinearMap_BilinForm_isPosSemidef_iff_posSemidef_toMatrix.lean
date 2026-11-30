-- Prove2me | solution 1 for LinearMap.BilinForm.isPosSemidef_iff_posSemidef_toMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:53:36.231702+00:00
-- url     : https://prove2.me/submissions/0f12dddd-5f07-4b92-9e47-774600f57720

import Theorems.hex_6d.hex_92.Thm_ContinuousBilinForm_isPosSemidef_iff_bilinForm
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_5f.hex_33.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F000_BM8fd8dc52


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]

section RCLike

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix

section ofMatrix

variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

end ofMatrix

end Matrix

section IsPos

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E)
    (b : Basis n ℝ E)

variable [Fintype n] [DecidableEq n]

end Real

end IsPos

end RCLike





variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)



variable {f}

variable (f)

variable {f} [Fintype n] [DecidableEq n]

theorem solution (f : LinearMap.BilinForm ℝ E)
    (b : Basis n ℝ E) :
    f.IsPosSemidef ↔ (LinearMap.BilinForm.toMatrix b f).PosSemidef := by
  rw [LinearMap.BilinForm.isPosSemidef_iff, LinearMap.BilinForm.toMatrix,
    LinearMap.isPosSemidef_iff_posSemidef_toMatrix b]
