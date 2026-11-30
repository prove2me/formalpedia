-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcSp.dblCone_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:56:41.965467+00:00
-- url     : https://prove2.me/submissions/a1fc1bc7-805c-4ff1-80df-08650b0e75e0

import Definitions.hex_67.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPfMono
import Definitions.hex_98.hex_1a.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHsRelPf
import Theorems.hex_bb.hex_28.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_cone_map_congr
import Theorems.hex_45.hex_8b.Thm_LateralTheory_CohomologicalPurity_Thom_inl_map
import Theorems.hex_e9.hex_fb.Thm_LateralTheory_CohomologicalPurity_Thom_map_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp
namespace LateralTheory.CohomologicalPurity.Thom.ExcSp
theorem _root_.solution (R : Type) [CommRing R] {P' P : Arrow Spc} (φ : P' ⟶ P) :
    coneMap R φ ≫ dblCone R P = dblCone R P' ≫ dblConeMap R φ := by
  unfold coneMap dblCone dblConeMap
  rw [← mappingCone.map_comp, ← mappingCone.map_comp]
  apply cone_map_congr
  · rw [← Functor.map_comp, ← Functor.map_comp]; exact congrArg (chains R).map (Arrow.w φ)
  · rw [← Functor.map_comp, ← Functor.map_comp, inl_map]
end LateralTheory.CohomologicalPurity.Thom.ExcSp
