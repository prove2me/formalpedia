-- Prove2me | solution 1 for GlobalTheory.QCoh.topologicalKrullDim_eq_iSup_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:56:42.259191+00:00
-- url     : https://prove2.me/submissions/49980ad9-5a6c-4f00-a5d8-748409463a27

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_75.hex_16.Thm_GlobalTheory_QCoh_topologicalKrullDim_mono
import Theorems.hex_c6.hex_a8.Thm_GlobalTheory_QCoh_topologicalKrullDim_le_of_isIrreducible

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
theorem _root_.solution {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {s : Set T} (hs : IsClosed s) :
    topologicalKrullDim s = ⨆ x ∈ s, topologicalKrullDim (closure {x} : Set T) := by
  refine le_antisymm (topologicalKrullDim_le_of_isIrreducible fun Z hZ hirr ↦ ?_)
    (iSup₂_le fun x hx ↦ topologicalKrullDim_mono
      (hs.closure_subset_iff.2 (Set.singleton_subset_iff.2 hx)))
  have hx := hirr.isGenericPoint_genericPoint_closure
  refine le_iSup₂_of_le hirr.genericPoint (hs.closure_subset_iff.2 hZ hx.mem)
    (topologicalKrullDim_mono ?_)
  rw [hx.def]
  exact subset_closure
end GlobalTheory.QCoh
