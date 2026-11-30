-- Prove2me | solution 1 for GlobalTheory.Forms.mem_symForms_iff_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:00:50.947037+00:00
-- url     : https://prove2.me/submissions/f8de6420-c446-410a-acd1-2a794f4ce56b

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear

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
variable (S : Type*) [Semiring S] (Y : Type*) [AddCommGroup Y] (A : Type*) [AddCommGroup A]
  [Module S A]
variable {S Y A}
namespace GlobalTheory.Forms
theorem _root_.solution {b : Bil Y ℤ} :
    b ∈ symForms ℤ Y ℤ ↔ LinearMap.BilinForm.IsSymm b :=
  ⟨fun h => ⟨h⟩, fun h => h.eq⟩
end GlobalTheory.Forms
