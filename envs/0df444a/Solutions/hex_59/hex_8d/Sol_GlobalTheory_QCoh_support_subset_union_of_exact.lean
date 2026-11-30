-- Prove2me | solution 1 for GlobalTheory.QCoh.support_subset_union_of_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:38:01.844345+00:00
-- url     : https://prove2.me/submissions/24a6dd0b-9720-41f6-ab04-594d4157edc4

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_bf.hex_31.Thm_GlobalTheory_QCoh_notMem_support_iff
import Theorems.hex_63.hex_f3.Thm_GlobalTheory_QCoh_exact_iff_stalkLinear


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
namespace GlobalTheory.QCoh
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.Exact) :
    support S.X₂ ⊆ support S.X₁ ∪ support S.X₃ := by
  intro x hx
  by_contra h
  rw [Set.mem_union, not_or, notMem_support_iff, notMem_support_iff] at h
  obtain ⟨h₁, h₃⟩ := h
  refine notMem_support_iff.2 (subsingleton_of_forall_eq 0 fun t ↦ ?_) hx
  obtain ⟨s, rfl⟩ := ((exact_iff_stalkLinear S).1 hS x t).1 (Subsingleton.elim _ _)
  rw [Subsingleton.elim s 0, map_zero]
end GlobalTheory.QCoh
