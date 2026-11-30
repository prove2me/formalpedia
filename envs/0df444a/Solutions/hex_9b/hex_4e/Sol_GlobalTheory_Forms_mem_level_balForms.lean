-- Prove2me | solution 1 for GlobalTheory.Forms.mem_level_balForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:20.88512+00:00
-- url     : https://prove2.me/submissions/c39dc2a7-6a84-4e3b-9a56-69ffe07d3ff5

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_14.hex_5c.Thm_GlobalTheory_Forms_isSaturated_balForms
import Theorems.hex_0b.hex_98.Thm_GlobalTheory_Forms_mem_level_of_saturated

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
theorem _root_.solution {O : Type*} [CommRing O] [StarRing O] [Module O Y] {M : ℤ}
    {b : Bil Y ℤ} :
    b ∈ level M (balForms ℤ O Y ℤ) ↔ b ∈ balForms ℤ O Y ℤ ∧ ∀ y y', M ∣ b y y' :=
  mem_level_of_saturated (isSaturated_balForms O Y)
end GlobalTheory.Forms
