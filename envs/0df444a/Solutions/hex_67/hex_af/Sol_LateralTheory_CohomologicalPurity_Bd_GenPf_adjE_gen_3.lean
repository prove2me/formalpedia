-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Bd.GenPf.adjE_gen
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:42:02.598486+00:00
-- url     : https://prove2.me/submissions/64899e9b-43e3-4e44-a6d5-a093312efd05

import Definitions.hex_bf.hex_bf.Def_Development_EtaleCohomology_CohomologicalPurity_LeafBdCut
import Definitions.hex_74.hex_2b.Def_Development_EtaleCohomology_CohomologicalPurity_FreePMapMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Bd
open LateralTheory.CohomologicalPurity.Bd.GenPf
variable (R : Type) [CommRing R]
theorem solution (P : PSh) (G : Shv R) (φ : (free R).obj P ⟶ G) (U : Scheme.{0}) (x : P.obj (op U)) :
    ((adjE R P G φ).app (op U)).hom (mk R x) = Sec.map φ (freeGen R P U x) := by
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
  | (try unfold adjE; try unfold app; try unfold Sec.map; first | rfl | ring | abel | norm_num | simp_all | grind)
