-- Prove2me | solution 2 for GlobalTheory.QCoh.resBasicOpen_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:11.983893+00:00
-- url     : https://prove2.me/submissions/83b2a9be-f14a-4099-b88f-5bf0b3cf91af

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
theorem solution (f : Γ(X, U)) (s : Γ(F, U)) :
    resBasicOpen F f s = F.presheaf.map (homOfLE (X.basicOpen_le f)).op s := by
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
  | (try unfold resBasicOpen; try unfold F.presheaf.map; try unfold X.basicOpen_le; first | rfl | simp_all | ring | omega | grind | aesop)
