-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.Bd.GenPf.adjE_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:42:40.429248+00:00
-- url     : https://prove2.me/submissions/39984e99-a4c4-4155-9183-83e858edc234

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
theorem solution (P : PSh) (G : Shv R) (φ : (free R).obj P ⟶ G) :
    adjE R P G φ = toSheafify Scheme.etaleTopology.{0} ((freeP R).obj P) ≫ φ.hom := by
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
  | (try unfold adjE; try unfold toSheafify; try unfold Scheme.etaleTopology; first | rfl | simp_all | ring | omega | grind | aesop)
