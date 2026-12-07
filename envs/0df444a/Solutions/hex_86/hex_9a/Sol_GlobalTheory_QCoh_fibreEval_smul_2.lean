-- Prove2me | solution 2 for GlobalTheory.QCoh.fibreEval_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:07:45.332785+00:00
-- url     : https://prove2.me/submissions/9811c4f2-4a7c-47f2-99cf-3d99f5eed2b1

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
theorem solution (x : U) (f : Γ(X, U)) (s : Γ(F, U)) :
    fibreEval F x (f • s) = X.evaluation U x x.2 f • fibreEval F x s := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
