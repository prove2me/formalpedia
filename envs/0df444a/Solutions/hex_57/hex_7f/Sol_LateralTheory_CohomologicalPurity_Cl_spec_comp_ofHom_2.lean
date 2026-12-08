-- Prove2me | solution 2 for LateralTheory.CohomologicalPurity.Cl.spec_comp_ofHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:24:17.153367+00:00
-- url     : https://prove2.me/submissions/8bc8c0dc-067b-4df0-b1b2-0a73692163d4

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl
theorem solution {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    Spec.map (CommRingCat.ofHom (g.comp f)) = Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) := by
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
  | (try unfold Spec.map; try unfold CommRingCat.ofHom; try unfold g.comp; first | rfl | ring | abel | norm_num | simp_all | grind)
