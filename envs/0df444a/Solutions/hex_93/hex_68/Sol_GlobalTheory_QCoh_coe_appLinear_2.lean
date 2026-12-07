-- Prove2me | solution 2 for GlobalTheory.QCoh.coe_appLinear
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:43.807916+00:00
-- url     : https://prove2.me/submissions/b4b84c9b-35d7-4d0d-8540-6918e2a26f56

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
universe w' w u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} {M N P : X.Modules} {U V : X.Opens}
theorem solution (φ : M ⟶ N) (U : X.Opens) : ⇑(appLinear φ U) = φ.app U := by 
  rfl
