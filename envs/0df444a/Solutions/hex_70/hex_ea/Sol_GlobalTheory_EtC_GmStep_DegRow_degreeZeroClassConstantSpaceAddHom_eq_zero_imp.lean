-- Prove2me | solution 1 for GlobalTheory.EtC.GmStep.DegRow.degreeZeroClassConstantSpaceAddHom_eq_zero_imp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T22:23:35.008995+00:00
-- url     : https://prove2.me/submissions/bf38e942-8c34-465c-a508-b53e62500ae0

import Mathlib
import Definitions.hex_39.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentVarUnit
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentMapIsIntegral
import Definitions.hex_c4.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialCochainClassesBasicProperties
import Definitions.hex_10.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeraySimplicialCocycleCoboundaryOfAcyclicLevels
import Definitions.hex_0d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChosenInjectiveResolutionEtaleSheafBasicPropertiStatement
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimplicialSpectralRowExactZeroOfAcyclic
import Theorems.hex_92.hex_06.Thm_GlobalTheory_EtC_GmStep_DegRow_degreeZeroClassConstantSpaceAddHom_represents
import Theorems.hex_5e.hex_cf.Thm_GlobalTheory_EtC_leray_inj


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
theorem _root_.solution (P : PSh) (s : (free R).obj P ⟶ F) (h : cls0 F P s = 0) : s = 0 :=
  (leray_inj R F (disc.obj P) 0 (fun k m hm hkm _ => by omega)).1 s (h ▸ degreeZeroClassConstantSpaceAddHom_represents F P s)
end GlobalTheory.EtC.GmStep.DegRow
