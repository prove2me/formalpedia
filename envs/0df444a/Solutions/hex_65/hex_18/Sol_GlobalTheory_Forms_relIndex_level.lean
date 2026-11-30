-- Prove2me | solution 1 for GlobalTheory.Forms.relIndex_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:03:41.140823+00:00
-- url     : https://prove2.me/submissions/75b39e06-1b91-49ea-80ac-e6c71a2db782

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_2c.hex_54.Thm_GlobalTheory_Forms_mem_level
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv

set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.Forms
variable {Y Y' : Type*} [AddCommGroup Y] [AddCommGroup Y']
namespace GlobalTheory.Forms
theorem _root_.solution [Module.Finite ℤ Y] [Module.Free ℤ Y] (M : ℕ)
    (L : Submodule ℤ (Bil Y ℤ)) :
    (level M L).toAddSubgroup.relIndex L.toAddSubgroup = M ^ Module.finrank ℤ L := by
  have : Module.Free ℤ L.toAddSubgroup.toIntSubmodule := inferInstance
  have : Module.Finite ℤ L.toAddSubgroup.toIntSubmodule := inferInstance
  have h := AddSubgroup.relIndex_map_nsmul M L.toAddSubgroup
  convert h using 2
  · ext b
    simp [mem_level]
  · rfl
end GlobalTheory.Forms
