-- Prove2me | solution 1 for GlobalTheory.Forms.pullback_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:48:28.782267+00:00
-- url     : https://prove2.me/submissions/20ffa3ab-72cd-4051-8706-4cd479dbdd42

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
variable (S : Type*) [Semiring S] {Y Y' Y'' : Type*} [AddCommGroup Y] [AddCommGroup Y']
  [AddCommGroup Y''] (A : Type*) [AddCommGroup A] [Module S A]
variable {S A}
namespace GlobalTheory.Forms
theorem _root_.solution {f : Y →ₗ[ℤ] Y'} (hf : Function.Surjective f) :
    Function.Injective (pullback S A f) := by
  intro b c h
  ext y y'
  obtain ⟨y, rfl⟩ := hf y
  obtain ⟨y', rfl⟩ := hf y'
  exact congr($h y y')
end GlobalTheory.Forms
