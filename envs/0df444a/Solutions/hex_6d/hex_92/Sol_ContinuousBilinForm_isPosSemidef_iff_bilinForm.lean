-- Prove2me | solution 1 for ContinuousBilinForm.isPosSemidef_iff_bilinForm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:46:36.964198+00:00
-- url     : https://prove2.me/submissions/77ff9edd-7045-4737-8d83-4ce4439b46f5

import Theorems.hex_8d.hex_9d.Thm_ContinuousBilinForm_isPosSemidef_iff
import Theorems.hex_32.hex_d8.Thm_ContinuousBilinForm_isPos_def
import Theorems.hex_1a.hex_97.Thm_ContinuousBilinForm_isSymm_def
import Theorems.hex_af.hex_09.Thm_ContinuousBilinForm_toBilinForm_apply
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_84.hex_12.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F005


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

theorem solution :
    f.IsPosSemidef ↔ (f.toBilinForm).IsPosSemidef := by
  rw [isPosSemidef_iff, LinearMap.BilinForm.isPosSemidef_def]
  simp [ContinuousBilinForm.isSymm_def, LinearMap.BilinForm.isSymm_def,
    ContinuousBilinForm.isPos_def, LinearMap.BilinForm.isNonneg_def,
    ContinuousBilinForm.toBilinForm_apply]
