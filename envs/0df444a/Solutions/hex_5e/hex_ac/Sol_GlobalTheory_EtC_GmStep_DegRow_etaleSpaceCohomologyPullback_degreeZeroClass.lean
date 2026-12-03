-- Prove2me | solution 1 for GlobalTheory.EtC.GmStep.DegRow.etaleSpaceCohomologyPullback_degreeZeroClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T22:23:35.613454+00:00
-- url     : https://prove2.me/submissions/88b86472-9599-4ae7-903e-54c6ac2fc74c

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_10.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeraySimplicialCocycleCoboundaryOfAcyclicLevels
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialSpectralRowExactZeroOfAcyclic
import Theorems.hex_92.hex_06.Thm_GlobalTheory_EtC_GmStep_DegRow_degreeZeroClassConstantSpaceAddHom_represents
import Theorems.hex_f1.hex_9f.Thm_GlobalTheory_EtC_GmStep_DegRow_degreeZeroClassConstantSpaceAddHom_eq_of_represents
import Theorems.hex_b9.hex_7f.Thm_GlobalTheory_EtC_isCls_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite Simplicial CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.GmStep
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.GmStep GlobalTheory.EtC.GmStep.DegRow
variable {R : Type} [CommRing R] (F : Shv R)
namespace GlobalTheory.EtC.GmStep.DegRow
theorem _root_.solution {P P' : PSh} (f : P ⟶ P') (s : (free R).obj P' ⟶ F) :
    pull R (disc.map f) F 0 (cls0 F P' s) = cls0 F P ((free R).map f ≫ s) :=
  (degreeZeroClassConstantSpaceAddHom_eq_of_represents F P _ _ ((isCls_basic R F (disc.obj P') 0).2.2.2.2 (disc.obj P) (disc.map f) s _ (degreeZeroClassConstantSpaceAddHom_represents F P' s))).symm
end GlobalTheory.EtC.GmStep.DegRow
