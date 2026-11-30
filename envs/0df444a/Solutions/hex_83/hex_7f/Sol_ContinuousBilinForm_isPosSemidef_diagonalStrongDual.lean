-- Prove2me | solution 1 for ContinuousBilinForm.isPosSemidef_diagonalStrongDual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T19:01:48.220134+00:00
-- url     : https://prove2.me/submissions/d57c9b2d-6ab1-4257-bd10-9d2c8676aa55

import Theorems.hex_30.hex_5c.Thm_ContinuousBilinForm_IsPos_nonneg_apply_self
import Theorems.hex_ae.hex_a9.Thm_ContinuousBilinForm_diagonalStrongDual_apply
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_84.hex_12.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F005
import Definitions.hex_b4.hex_1a.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F007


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

section Real

section NormedSpace

variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)

section IsPosSemidef

variable {f}

variable (f)

variable {f} [Fintype n] [DecidableEq n]

end IsPosSemidef

end NormedSpace

section InnerProductSpace

variable [InnerProductSpace ℝ E]

open scoped InnerProductSpace

variable [Fintype n] [DecidableEq n] (b : OrthonormalBasis n ℝ E)

end InnerProductSpace

end Real



variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

section RCLike

variable [RCLike 𝕜] [∀ i, NormedSpace 𝕜 (E i)]
    (L : (i : ι) → ContinuousBilinForm 𝕜 (StrongDual 𝕜 (E i)))

end RCLike



variable [∀ i, NormedSpace ℝ (E i)] {L : (i : ι) → ContinuousBilinForm ℝ (StrongDual ℝ (E i))}

theorem solution (hL : ∀ i, (L i).IsPosSemidef) :
    (diagonalStrongDual L).IsPosSemidef := {
  map_symm x y := by
    simp_rw [diagonalStrongDual_apply, fun i ↦ (hL i).map_symm]
  nonneg_re_apply_self x := by
    simp only [diagonalStrongDual_apply, map_sum, RCLike.re_to_real]
    exact Finset.sum_nonneg fun i _ ↦ (hL i).nonneg_apply_self _
}
