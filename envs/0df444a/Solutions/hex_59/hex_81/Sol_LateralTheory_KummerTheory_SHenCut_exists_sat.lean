-- Prove2me | solution 1 for LateralTheory.KummerTheory.SHenCut.exists_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:24:19.931758+00:00
-- url     : https://prove2.me/submissions/bfc0ddb4-214d-49cc-bce5-ae8a6f5e4e28

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Functor.Flat
import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.SHenCut
namespace LateralTheory.KummerTheory.SHenCut
theorem _root_.solution {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) : ∃ (J : Type) (_ : SmallCategory J) (_ : IsFiltered J)
    (D : J ⥤ CommRingCat.{0}) (u : (Functor.const J).obj R ⟶ D) (e : D ⟶ (Functor.const J).obj Ω),
    Sat D (Cocone.mk Ω e) ∧ ∀ j, (u.app j).hom.Etale ∧ u.app j ≫ e.app j = s := by
  let E := equivSmallModel.{0} (Nb s)
  refine ⟨SmallModel.{0} (Nb s), inferInstance, IsFiltered.of_equivalence E, E.inverse ⋙ Nb.ring s,
    { app := fun j => (E.inverse.obj j).left.hom, naturality := fun j k f => ?_ },
    { app := fun j => (E.inverse.obj j).hom.right, naturality := fun j k f => ?_ }, ?_, fun j => ⟨?_, ?_⟩⟩
  · exact (Category.id_comp _).trans (Under.w ((MorphismProperty.Under.forget Et ⊤ R).map (E.inverse.map f).left)).symm
  · exact (congrArg (fun t => t.right) (CostructuredArrow.w (E.inverse.map f))).trans (Category.comp_id _).symm
  · intro j B φ β hφ hβ
    have hw : (E.inverse.obj j).left.hom ≫ (E.inverse.obj j).hom.right = s := Under.w (E.inverse.obj j).hom
    let A : MorphismProperty.Under Et ⊤ R := MorphismProperty.Under.mk ⊤ ((E.inverse.obj j).left.hom ≫ φ)
      (Et.comp_mem _ _ (E.inverse.obj j).left.prop hφ)
    let N : Nb s := CostructuredArrow.mk (Y := A) (Under.homMk β
      ((Category.assoc _ _ _).trans ((congrArg (fun t => (E.inverse.obj j).left.hom ≫ t) hβ).trans hw)))
    let m : E.inverse.obj j ⟶ N := CostructuredArrow.homMk (MorphismProperty.Under.homMk φ rfl trivial)
      (Under.UnderMorphism.ext hβ)
    refine ⟨E.functor.obj N, E.inverse.preimage (m ≫ E.unit.app N), (Nb.ring s).map (E.unit.app N), ?_, ?_⟩
    · change (Nb.ring s).map m ≫ _ = (Nb.ring s).map (E.inverse.map _)
      rw [Functor.map_preimage, Functor.map_comp]
    · exact congrArg (fun t => t.right) (CostructuredArrow.w (E.unit.app N))
  · exact (E.inverse.obj j).left.prop
  · exact Under.w (E.inverse.obj j).hom
end LateralTheory.KummerTheory.SHenCut
