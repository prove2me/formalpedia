-- Prove2me | solution 1 for ContinuousBilinForm.inner_toMatrix_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:30:17.678338+00:00
-- url     : https://prove2.me/submissions/b5f4d2ef-7efd-483b-8a7b-97595a17d113

import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_91.hex_d9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F006
import Theorems.hex_b2.hex_3e.Thm_ContinuousBilinForm_inner_apply
import Theorems.hex_41.hex_5f.Thm_ContinuousBilinForm_toMatrix_apply
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]

section RCLike

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section Matrix

variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix

end Matrix

section IsPos

end IsPos

end RCLike

section NormedSpace

variable [NormedSpace ℝ E] (f : ContinuousBilinForm ℝ E) (b : Basis n ℝ E)

end NormedSpace

variable [InnerProductSpace ℝ E]

open scoped InnerProductSpace

variable [Fintype n] [DecidableEq n] (b : OrthonormalBasis n ℝ E)
theorem solution : (ContinuousBilinForm.inner E).toMatrix b.toBasis = 1 := by
  ext i j
  simp [Matrix.one_apply, ContinuousBilinForm.inner_apply, b.inner_eq]
