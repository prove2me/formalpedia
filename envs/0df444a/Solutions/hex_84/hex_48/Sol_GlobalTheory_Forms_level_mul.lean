-- Prove2me | solution 1 for GlobalTheory.Forms.level_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:06.942746+00:00
-- url     : https://prove2.me/submissions/827432e3-f116-48df-8b0d-0ae45afd5f86

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_c2.hex_87.Thm_GlobalTheory_Forms_smul_mem_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
namespace GlobalTheory.Forms
theorem _root_.solution (M N : ℤ) (L : Submodule ℤ (Bil Y ℤ)) :
    level (M * N) L = level M (level N L) := by
  ext b
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨N • c, smul_mem_level N hc, (mul_smul M N c).symm⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨c, hc, mul_smul M N c⟩
end GlobalTheory.Forms
