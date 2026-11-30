-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.conA_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:08:08.179155+00:00
-- url     : https://prove2.me/submissions/e5a17367-1da1-487b-b893-2cce8fac84ff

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
    conA φ I1 I2 D s t he k ≫ (sysA I1 I2 D s).map f.op = conA φ I1 I2 D s t he j := by
  have e : Spec.map (t.app k) ≫ Spec.map (D.map f) = Spec.map (t.app j) := by
    rw [← Spec.map_comp, t_nat D t f]
  exact (mapA_comp (Spec.map (t.app k)) (Spec.map (D.map f)) (oj D s I1 j) (oj D s I2 j) (oj D s I1 k) (oj D s I2 k)
    (off B (I1.map φ)) (off B (I2.map φ)) (oj_pre D s I1 f).le ((oj_pre D s I2 f).le) (oinf_pre φ D s t I1 he k).le ((oinf_pre φ D s t I2 he k).le)
    (by rw [e]; exact (oinf_pre φ D s t I1 he j).le) (by rw [e]; exact (oinf_pre φ D s t I2 he j).le)).trans (mapA_congr e _ _ _ _ _ _ _ _)
end LateralTheory.CohomologicalPurity
