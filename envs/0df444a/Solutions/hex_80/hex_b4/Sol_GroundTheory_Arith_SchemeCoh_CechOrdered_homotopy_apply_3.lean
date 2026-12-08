-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.CechOrdered.homotopy_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:41:44.981436+00:00
-- url     : https://prove2.me/submissions/ef3b3aad-f7ed-4e0b-b0c8-8e13f0c51c2e

import Mathlib
import Definitions.hex_e2.hex_15.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechLeray
import Definitions.hex_01.hex_d2.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechOrdered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory Opposite TopologicalSpace
universe w u
open GroundTheory.Arith.SchemeCoh.CechOrdered
variable {ι : Type w} [LinearOrder ι] {X : TopCat.{u}} (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u})
  (U : ι → Opens X)
variable {P U}
theorem solution (q : ℕ) (σ : Cochain P U (q + 1)) (i : Fin (q + 1) → ι) :
    homotopy P U q σ i = pair σ (inter U i) (hom q i) := by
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
  | (try unfold pair; try unfold inter; first | rfl | simp_all | ring | omega | grind | aesop)
