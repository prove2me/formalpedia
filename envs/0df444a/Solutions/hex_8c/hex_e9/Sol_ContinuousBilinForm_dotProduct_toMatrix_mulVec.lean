-- Prove2me | solution 1 for ContinuousBilinForm.dotProduct_toMatrix_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:32:06.621122+00:00
-- url     : https://prove2.me/submissions/33543c27-124d-427a-808a-189ab3aaaa27

import Theorems.hex_41.hex_5f.Thm_ContinuousBilinForm_toMatrix_apply
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002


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

theorem solution (x y : n → 𝕜) :
    x ⬝ᵥ (f.toMatrix b) *ᵥ y = f (b.equivFun.symm x) (b.equivFun.symm y) := by
  simp only [dotProduct, Matrix.mulVec_eq_sum, op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply,
    Matrix.transpose_apply, toMatrix_apply, smul_eq_mul, Finset.mul_sum, Basis.equivFun_symm_apply,
    map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  ring
