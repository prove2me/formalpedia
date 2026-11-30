-- Prove2me | solution 1 for GlobalTheory.QCoh.suppDim_eq_max_of_shortExact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:18:16.412809+00:00
-- url     : https://prove2.me/submissions/6c35b9cb-c3d6-4bde-af84-5aae6dc40005

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_QCoh_isClosed_support
import Theorems.hex_44.hex_39.Thm_GlobalTheory_QCoh_support_eq_union_of_shortExact
import Theorems.hex_be.hex_7a.Thm_GlobalTheory_QCoh_topologicalKrullDim_union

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
theorem _root_.solution {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [IsFiniteQC S.X₁] [IsFiniteQC S.X₃] : suppDim S.X₂ = max (suppDim S.X₁) (suppDim S.X₃) := by
  rw [suppDim, support_eq_union_of_shortExact hS]
  exact topologicalKrullDim_union (isClosed_support _) (isClosed_support _)
end GlobalTheory.QCoh
