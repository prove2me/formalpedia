-- Prove2me | solution 1 for GlobalTheory.Forms.mem_level_symForms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:26:22.807127+00:00
-- url     : https://prove2.me/submissions/b04de6bd-246a-4954-84ae-50c60753e468

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_8f.hex_49.Thm_GlobalTheory_Forms_isSaturated_symForms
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
theorem _root_.solution {M : ℤ} {b : Bil Y ℤ} :
    b ∈ level M (symForms ℤ Y ℤ) ↔ b ∈ symForms ℤ Y ℤ ∧ ∀ y y', M ∣ b y y' :=
  mem_level_of_saturated (isSaturated_symForms Y)
end GlobalTheory.Forms
