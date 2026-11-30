-- Prove2me | solution 1 for GlobalTheory.QCoh.assPoints_eq_empty_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:58:43.732215+00:00
-- url     : https://prove2.me/submissions/bb68c2ae-e362-444a-bb3a-9e5ff3af5724

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_01.hex_43.Thm_GlobalTheory_QCoh_support_eq_empty_iff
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
theorem _root_.solution [F.IsQuasicoherent] : assPoints F = ∅ ↔ IsZero F := by
  rw [← support_eq_empty_iff]
  refine ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_,
    fun h ↦ Set.subset_eq_empty (assPoints_subset_support F) h⟩
  obtain ⟨y, hy, -⟩ := exists_mem_assPoints_specializes hx
  exact Set.eq_empty_iff_forall_notMem.1 h y hy
end GlobalTheory.QCoh
