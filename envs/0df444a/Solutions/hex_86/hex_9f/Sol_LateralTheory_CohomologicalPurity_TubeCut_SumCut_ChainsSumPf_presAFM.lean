-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presAFM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:09.28358+00:00
-- url     : https://prove2.me/submissions/adb6854f-4870-4469-a62c-d937e7f483bd

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
import Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut LateralTheory.CohomologicalPurity.TubeCut.SumCut LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
theorem _root_.solution {C : Type*} [Category* C] [Preadditive C] (J : Type*) [Category* J] [HasColimitsOfShape J C] :
    PreservesColimitsOfShape J (AlgebraicTopology.alternatingFaceMapComplex C) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro n
  let φ : (evaluation _ C).obj (op (SimplexCategory.mk n)) ≅
      AlgebraicTopology.alternatingFaceMapComplex C ⋙ HomologicalComplex.eval C _ n :=
    NatIso.ofComponents (fun X => Iso.refl _) (fun {X Y} f => (Category.comp_id _).trans (Category.id_comp _).symm)
  exact preservesColimitsOfShape_of_natIso φ
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
