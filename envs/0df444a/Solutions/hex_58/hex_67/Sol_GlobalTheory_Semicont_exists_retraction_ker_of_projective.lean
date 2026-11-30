-- Prove2me | solution 1 for GlobalTheory.Semicont.exists_retraction_ker_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:11:52.687232+00:00
-- url     : https://prove2.me/submissions/71d21dd1-38c0-4156-8389-830c4422f11e

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution (g : M₁ →ₗ[R] M₂)
    [Module.Projective R (LinearMap.range g)] :
    ∃ r : M₁ →ₗ[R] LinearMap.ker g, r ∘ₗ (LinearMap.ker g).subtype = LinearMap.id := by
  obtain ⟨t, ht⟩ := Module.projective_lifting_property g.rangeRestrict LinearMap.id
    g.surjective_rangeRestrict
  have ht' : ∀ y, g (t y) = y := fun y => congrArg Subtype.val (LinearMap.congr_fun ht y)
  refine ⟨(LinearMap.id - t ∘ₗ g.rangeRestrict).codRestrict _ fun x => by simp [ht'], ?_⟩
  ext x
  have : g.rangeRestrict x = 0 := Subtype.ext x.2
  simp [this]
end GlobalTheory.Semicont
