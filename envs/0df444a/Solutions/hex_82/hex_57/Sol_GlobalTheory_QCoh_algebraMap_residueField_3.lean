-- Prove2me | solution 3 for GlobalTheory.QCoh.algebraMap_residueField
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:36:11.66929+00:00
-- url     : https://prove2.me/submissions/ddf6a33c-1798-498c-a13a-0517ffa72f03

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
theorem solution (x : X) :
    algebraMap (X.presheaf.stalk x) (X.residueField x) = (X.residue x).hom := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold algebraMap; try unfold X.presheaf.stalk; try unfold X.residueField; first | rfl | ring | abel | norm_num | simp_all | grind)
