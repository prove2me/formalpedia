-- Prove2me | solution 1 for ContinuousBilinForm.toMatrix_ofMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:45:05.567637+00:00
-- url     : https://prove2.me/submissions/55d56f82-cefc-4aa5-98d2-4815160ac83c

import Theorems.hex_22.hex_e1.Thm_ContinuousBilinForm_apply_eq_dotProduct_toMatrix_mulVec
import Theorems.hex_76.hex_fc.Thm_ContinuousBilinForm_ofMatrix_apply
import Theorems.hex_1f.hex_13.Thm_ContinuousBilinForm_ofMatrix_orthonormalBasis
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_4e.hex_1b.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F003


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm



variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix



variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

theorem solution : ofMatrix (f.toMatrix b) b = f := by
  ext x y
  rw [ofMatrix_apply, f.apply_eq_dotProduct_toMatrix_mulVec b]
