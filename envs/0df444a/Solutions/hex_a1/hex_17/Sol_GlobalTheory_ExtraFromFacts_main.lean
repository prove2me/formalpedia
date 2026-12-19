-- Prove2me | solution 1 for GlobalTheory.ExtraFromFacts.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:36:29.679776+00:00
-- url     : https://prove2.me/submissions/edaf4493-4f35-438e-ac67-b7e09fc41f20

import Mathlib
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_2f.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CentralIdemCoeff
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundOfTwistingEigenSeriesFactsStatement
import Definitions.hex_2d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JointConditionOfEigenCentralSeriesStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StepsOfArtinReciprocityStatement
import Definitions.hex_79.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtraBoundOfTwistingEigenFacts
import Theorems.hex_6a.hex_36.Thm_Formalism_HC_HostRaw_artin
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_29.hex_4a.Thm_GlobalTheory_T_bound_of_twisting_eigen_series_facts
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_T_joint_condition_of_eigen_central_series
import Theorems.hex_3e.hex_22.Thm_GlobalTheory_T_steps_of_artin_reciprocity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open GlobalTheory GlobalTheory.ExtraFromFacts
namespace GlobalTheory.ExtraFromFacts
theorem _root_.solution : Hypotheses₂ → ∃ (C : ℝ) (CT : ℕ), 0 ≤ C ∧ ∀ (D : D7) (nch : NChoice D), GlobalTheory.NFacts.Facts D nch → (PairedCharacterCondition.tieChi (D := D) ∧ (∃ Q : PairedCharacterCondition.Pend (D), PairedCharacterCondition.admDZ Q ∧ GlobalTheory.Pass.EigSpan Q) ∧ GlobalTheory.Pass.TieInePoly (D) ∧ GlobalTheory.TypeLeaf.SerLoc (D)) → Extra D C CT := by
  intro hP
  obtain ⟨CT, hCT⟩ := GlobalTheory.T.bound_of_twisting_eigen_series_facts hP
  refine ⟨8 * (CT : ℝ), CT, by positivity, ?_⟩
  intro D nch hf h
  refine ⟨?_, hCT D nch hf h⟩
  obtain ⟨hchi, ⟨Q, hDZ, hE⟩, hine, hser⟩ := h
  have hS := GlobalTheory.T.steps_of_artin_reciprocity hP.artin
  exact GlobalTheory.T.joint_condition_of_eigen_central_series D Q hE (hS.2.1 hS.1 D Q) hser hf.Conclusion1.1 hf.what₂.a.tieLab
    hf.adm.1.1.1 hf.adm.1.1.2.2.1 hf.adm.1.1.2.2.2.2.2.2
end GlobalTheory.ExtraFromFacts
