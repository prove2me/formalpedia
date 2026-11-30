-- Prove2me | solution 1 for LateralTheory.KummerTheory.SHenCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:00.997176+00:00
-- url     : https://prove2.me/submissions/56bcb0ff-6af6-454f-bfc9-1a63271a1c84

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Functor.Flat
import Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
import Theorems.hex_59.hex_81.Thm_LateralTheory_KummerTheory_SHenCut_exists_sat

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
theorem _root_.solution (h1 : SatUnit) (h2 : SatRoot) (h3 : SHOfLift) : LateralTheory.KummerTheory.StrictHenselization := by
  intro R 𝔭
  let Ω := AlgebraicClosure 𝔭.asIdeal.ResidueField
  let s : R →+* Ω := (algebraMap 𝔭.asIdeal.ResidueField Ω).comp (algebraMap R 𝔭.asIdeal.ResidueField)
  have hs : RingHom.ker s = 𝔭.asIdeal := by
    rw [RingHom.ker_comp_of_injective _ (algebraMap 𝔭.asIdeal.ResidueField Ω).injective,
      Ideal.ker_algebraMap_residueField]
  obtain ⟨J, _, _, D, u, e, hsat, hu⟩ := exists_sat (Ω := CommRingCat.of Ω) (CommRingCat.ofHom s)
  have hF : IsField (Cocone.mk (F := D) (CommRingCat.of Ω) e).pt := Field.toIsField Ω
  refine ⟨J, inferInstance, inferInstance, D, colimit.cocone D, colimit.isColimit D, u,
    h3 _ Ω _ (h1 D _ (colimit.isColimit D) _ hF hsat) (h2 D _ (colimit.isColimit D) _ hF hsat), fun j => ⟨(hu j).1, ?_⟩⟩
  let ej : D.obj j →+* Ω := (e.app j).hom
  refine ⟨⟨RingHom.ker ej, RingHom.ker_isPrime ej⟩, ?_⟩
  have : ej.comp (u.app j).hom = s := congrArg CommRingCat.Hom.hom (hu j).2
  exact (congrArg RingHom.ker this).trans hs
end LateralTheory.KummerTheory.SHenCut
