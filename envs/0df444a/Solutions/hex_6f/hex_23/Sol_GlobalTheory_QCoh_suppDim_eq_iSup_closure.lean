-- Prove2me | solution 1 for GlobalTheory.QCoh.suppDim_eq_iSup_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:00:33.927434+00:00
-- url     : https://prove2.me/submissions/50f4af47-db29-4e21-a020-6bce145ed998

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_d8.hex_bd.Thm_GlobalTheory_QCoh_isClosed_support
import Theorems.hex_87.hex_19.Thm_GlobalTheory_QCoh_topologicalKrullDim_eq_iSup_closure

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
theorem _root_.solution [IsFiniteQC F] :
    suppDim F = ⨆ x ∈ support F, topologicalKrullDim (closure {x} : Set X) :=
  topologicalKrullDim_eq_iSup_closure (isClosed_support F)
end GlobalTheory.QCoh
