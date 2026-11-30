-- Prove2me | solution 1 for GlobalTheory.Forms.dualMap_balInclusion_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:10:00.343466+00:00
-- url     : https://prove2.me/submissions/83a994fd-4b12-4947-9fbb-a92848d6abb1

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_7d.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_MemSaturatedOrderIsoSubspaceSpanSymmApply
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_GlActionMemBalFormsOfSemilinear
import Theorems.hex_9a.hex_22.Thm_GlobalTheory_Forms_BalSq_dualEquiv_mkQ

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
variable {S : Type*} [Semiring S] (O : Type*) [CommRing O] [StarRing O] {Y Y' : Type*} [AddCommGroup Y] [Module O Y]
  [AddCommGroup Y'] [Module O Y'] {A : Type*} [AddCommGroup A]
variable {O}
variable [Module S A]
variable (O Y)
namespace GlobalTheory.Forms
theorem _root_.solution [Module.Finite ℤ Y] [Module.Free ℤ Y] :
    Function.Surjective (balInclusion O Y).dualMap := by
  intro l
  obtain ⟨x, rfl⟩ := (BalSq.dualEquiv O Y).surjective l
  obtain ⟨x, rfl⟩ := (balRel O Y).mkQ_surjective x
  exact ⟨_, (BalSq.dualEquiv_mkQ x).symm⟩
end GlobalTheory.Forms
