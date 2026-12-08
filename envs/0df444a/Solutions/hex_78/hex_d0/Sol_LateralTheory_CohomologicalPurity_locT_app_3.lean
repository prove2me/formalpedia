-- Prove2me | solution 3 for LateralTheory.CohomologicalPurity.locT_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:09:46.410734+00:00
-- url     : https://prove2.me/submissions/f885005c-443c-4600-9658-830063a32e15

import Definitions.hex_cf.hex_5e.Def_Development_EtaleCohomology_CohomologicalPurity_LeafOffContPf
import Definitions.hex_3d.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_OffContBasicPfR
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
open LateralTheory LateralTheory.CohomologicalPurity
variable {A B : Type} [CommRing A] [CommRing B] (f : A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (φ : A →+* B) (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
  (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ)
theorem solution (j : J) (c : Localization.Away ((s.app j).hom f)) :
    (locT f D s φ t he).app j c = awMap (t.app j).hom _ _ (t_eq D s φ t he j f) c := by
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
  | (try unfold locT; try unfold app; try unfold awMap; first | rfl | ring | abel | norm_num | simp_all | grind)
