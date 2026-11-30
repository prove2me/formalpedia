-- Prove2me | solution 1 for GlobalTheory.QCoh.mem_assPoints_of_forall_specializes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:59:01.984734+00:00
-- url     : https://prove2.me/submissions/80a1636f-d0e8-4fa7-987b-5796f9566803

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_95.hex_4f.Thm_GlobalTheory_QCoh_assPoints_subset_support
import Theorems.hex_9f.hex_8d.Thm_GlobalTheory_QCoh_exists_mem_assPoints_specializes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite TensorProduct IsLocalRing
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {F G H : X.Modules} {U V : X.Opens}
variable [IsLocallyNoetherian X]
namespace GlobalTheory.QCoh
theorem _root_.solution [F.IsQuasicoherent] {x : X} (hx : x ∈ support F)
    (h : ∀ y ∈ support F, y ⤳ x → y = x) : x ∈ assPoints F := by
  obtain ⟨y, hy, hyx⟩ := exists_mem_assPoints_specializes hx
  exact h y (assPoints_subset_support F hy) hyx ▸ hy
end GlobalTheory.QCoh
