-- Prove2me | solution 2 for GlobalTheory.QCoh.resModule_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:18:32.287906+00:00
-- url     : https://prove2.me/submissions/86384c4a-e74e-4f37-8ea1-387fa0e128a5

import Mathlib
import Definitions.hex_b7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsQuasicoherentOfForallExistsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.QCoh
variable {X : Scheme.{u}} (F : X.Modules) {U V W : X.Opens}
theorem solution (h : V ≤ U) (r : Γ(X, U)) (s : Γ(F, V)) :
    letI := resModule F h
    r • s = X.presheaf.map (homOfLE h).op r • s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
