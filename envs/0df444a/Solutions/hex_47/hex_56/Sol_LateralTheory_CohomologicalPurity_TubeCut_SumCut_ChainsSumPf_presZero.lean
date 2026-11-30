-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf.presZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:44:11.110351+00:00
-- url     : https://prove2.me/submissions/ef38cfd9-1190-4240-bd10-457379baa64b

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
theorem _root_.solution {D : Type*} [Category* D] {J : Type*} [Category* J] (G : D ⥤ C) (hG : ∀ X, IsZero (G.obj X)) :
    PreservesColimitsOfShape J G :=
  ⟨fun {_} => ⟨fun {s} _ => ⟨zeroColim G hG s⟩⟩⟩
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
