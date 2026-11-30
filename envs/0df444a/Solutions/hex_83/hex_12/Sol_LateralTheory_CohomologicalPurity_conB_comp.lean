-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.conB_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:07:37.059807+00:00
-- url     : https://prove2.me/submissions/7b7fbbca-5021-412d-8948-e73433540207

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
import Theorems.hex_65.hex_9b.Thm_LateralTheory_CohomologicalPurity_t_nat
import Theorems.hex_47.hex_cd.Thm_LateralTheory_CohomologicalPurity_dbl_map_comp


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
variable {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (I1 I2 : Ideal A) {J : Type} [SmallCategory J]
  (D : J ⥤ CommRingCat.{0}) (s : (Functor.const J).obj (CommRingCat.of A) ⟶ D)
  (t : D ⟶ (Functor.const J).obj (CommRingCat.of B))
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution (he : ∀ j, s.app j ≫ t.app j = CommRingCat.ofHom φ) (j k : J) (f : j ⟶ k) :
    conB φ I1 I2 D s t he k ≫ (sysB I1 I2 D s).map f.op = conB φ I1 I2 D s t he j := by
  have e : Spec.map (t.app k) ≫ Spec.map (D.map f) = Spec.map (t.app j) := by
    rw [← Spec.map_comp, t_nat D t f]
  exact (mapA_comp (Spec.map (t.app k)) (Spec.map (D.map f)) (oj D s I1 j) (oj D s I1 j ⊔ oj D s I2 j) (oj D s I1 k) (oj D s I1 k ⊔ oj D s I2 k)
    (off B (I1.map φ)) (off B (I1.map φ) ⊔ off B (I2.map φ)) (oj_pre D s I1 f).le (ojsup_pre D s I1 I2 f) (oinf_pre φ D s t I1 he k).le (oinfsup_pre φ I1 I2 D s t he k)
    (by rw [e]; exact (oinf_pre φ D s t I1 he j).le) (by rw [e]; exact oinfsup_pre φ I1 I2 D s t he j)).trans (mapA_congr e _ _ _ _ _ _ _ _)
end LateralTheory.CohomologicalPurity
