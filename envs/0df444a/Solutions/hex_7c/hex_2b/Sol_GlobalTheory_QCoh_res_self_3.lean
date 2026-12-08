-- Prove2me | solution 3 for GlobalTheory.QCoh.res_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:05:31.677772+00:00
-- url     : https://prove2.me/submissions/83a251c7-5633-4bbd-ac3c-754422951485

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
theorem solution (h : U ≤ U) (s : Γ(F, U)) : F.presheaf.map (homOfLE h).op s = s := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold F.presheaf.map; first | rfl | simp_all | ring | omega | grind | aesop)
