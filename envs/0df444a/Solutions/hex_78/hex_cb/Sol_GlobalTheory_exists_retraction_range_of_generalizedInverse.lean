-- Prove2me | solution 1 for GlobalTheory.exists_retraction_range_of_generalizedInverse
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:00:35.932972+00:00
-- url     : https://prove2.me/submissions/1f989254-ca60-4378-9362-c61f788bf453

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange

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
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
namespace GlobalTheory
theorem _root_.solution (φ : E →ₗ[R] F) (s : F →ₗ[R] E)
    (hs : φ ∘ₗ s ∘ₗ φ = φ) :
    ∃ r : F →ₗ[R] LinearMap.range φ, r ∘ₗ (LinearMap.range φ).subtype = LinearMap.id := by
  refine ⟨φ.rangeRestrict ∘ₗ s, LinearMap.ext ?_⟩
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext (LinearMap.congr_fun hs x)
end GlobalTheory
