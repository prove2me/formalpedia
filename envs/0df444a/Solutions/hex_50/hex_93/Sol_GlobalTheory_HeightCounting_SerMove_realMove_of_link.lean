-- Prove2me | solution 1 for GlobalTheory.HeightCounting.SerMove.realMove_of_link
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T07:44:29.120752+00:00
-- url     : https://prove2.me/submissions/b139e3ba-7af4-4c66-bb83-a4c2fb9cd664

import Mathlib
import Definitions.hex_32.hex_29.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RealMoveOfParts
import Definitions.hex_be.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesCoefficientFieldFiniteGroupEqStatement
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFramesLatticesModelsAgreeStatement
import Definitions.hex_42.hex_00.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedConstructionStatesCharactersAgreeStatement
import Definitions.hex_33.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFiniteGroupsLevelsCorrespondStatement
import Definitions.hex_41.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesTuplePlacesOverFixedCharacterPrimeStatement
import Definitions.hex_93.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinkedStatesFockPolynomialsAgreeStatement
import Definitions.hex_3f.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalFormsLinkedConstructionStatesIdentifiedStatement
import Definitions.hex_0c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealMoveOfLink
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_57.hex_d3.Thm_GlobalTheory_HeightCounting_SerMove_realMove_of_parts
import Theorems.hex_54.hex_72.Thm_GlobalTheory_T_linkedStates_coefficientField_finiteGroup_eq
import Theorems.hex_01.hex_eb.Thm_GlobalTheory_T_linkedStates_finiteGroups_levels_correspond
import Theorems.hex_24.hex_c8.Thm_GlobalTheory_T_linkedStates_fockPolynomials_agree
import Theorems.hex_db.hex_16.Thm_GlobalTheory_T_linkedStates_frames_lattices_models_agree
import Theorems.hex_70.hex_6b.Thm_GlobalTheory_T_linkedStates_tuplePlaces_over_fixedCharacterPrime
import Theorems.hex_16.hex_e6.Thm_GlobalTheory_T_linked_construction_states_characters_agree
import Theorems.hex_e2.hex_03.Thm_GlobalTheory_T_rationalForms_linkedConstructionStates_identified
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.TwistChoice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
open GlobalTheory.HeightCounting.SerMove
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.SerMove
namespace GlobalTheory.HeightCounting.SerMove
theorem _root_.solution : ∀ {K : Ctx} {B B' : Base} {f : Top.Fr B.toPre} {f' : Top.Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T} {w' : ColW B' f' T'} {P : Pre2 K w} {P' : Pre2 K w'} (x : St P) (x' : St P') (ι : (Dof x).what₂.LL →+* (Dof x').what₂.LL) (e : ↥(Dof x').LL0 ≃+* ↥(Dof x).LL0) (g : Geo x) (g' : Geo x'), Link x x' ι e g g' → ∀ (hg : GlobalTheory.RealGeo.InGeo g) (hg' : GlobalTheory.RealGeo.InGeo g') (a : BigHost (Dof x)) (a' : BigHost (Dof x')), Nonempty (GlobalTheory.TwInputs.Move.RealMove (sideAt x g hg a) (sideAt x' g' hg' a') ι) :=
  fun x x' ι e g g' l hg hg' a a' =>
    let ⟨eK, γ, h1, h2⟩ := GlobalTheory.T.linkedStates_coefficientField_finiteGroup_eq x x' ι e g g' l hg hg' a a'
    realMove_of_parts (GlobalTheory.T.linkedStates_frames_lattices_models_agree x x' ι e g g' l hg hg' a a') (GlobalTheory.T.linked_construction_states_characters_agree x x' ι e g g' l hg hg' a a')
      (GlobalTheory.T.linkedStates_finiteGroups_levels_correspond x x' ι e g g' l hg hg' a a' γ h2) (GlobalTheory.T.linkedStates_tuplePlaces_over_fixedCharacterPrime x x' ι e g g' l hg hg' a a')
      (GlobalTheory.T.linkedStates_fockPolynomials_agree x x' ι e g g' l hg hg' a a') (GlobalTheory.T.rationalForms_linkedConstructionStates_identified x x' ι e g g' l hg hg' a a' eK γ h1 h2)
end GlobalTheory.HeightCounting.SerMove
