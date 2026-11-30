-- Prove2me | solution 1 for GlobalTheory.QCoh.assPoints_subset_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:31.446841+00:00
-- url     : https://prove2.me/submissions/4e9b88d2-b1e1-4569-94a9-46c2180bb4aa

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff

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
variable (F)
namespace GlobalTheory.QCoh
theorem _root_.solution : assPoints F ⊆ support F := fun _ hx ↦ by
  by_contra h
  have := notMem_support_iff.1 h
  exact not_isAssociatedPrime_of_subsingleton hx
end GlobalTheory.QCoh
