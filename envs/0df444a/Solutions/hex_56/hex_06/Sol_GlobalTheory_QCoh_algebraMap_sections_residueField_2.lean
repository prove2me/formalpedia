-- Prove2me | solution 2 for GlobalTheory.QCoh.algebraMap_sections_residueField
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:06.629691+00:00
-- url     : https://prove2.me/submissions/cd125c92-d157-443e-852f-c65e41749590

import Mathlib
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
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
theorem solution (x : U) :
    algebraMap Γ(X, U) (X.residueField (x : X)) = (X.evaluation U x x.2).hom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
