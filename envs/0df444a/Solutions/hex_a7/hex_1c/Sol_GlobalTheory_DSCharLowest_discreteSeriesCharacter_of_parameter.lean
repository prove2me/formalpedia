-- Prove2me | solution 1 for GlobalTheory.DSCharLowest.discreteSeriesCharacter_of_parameter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:05:00.25983+00:00
-- url     : https://prove2.me/submissions/3ba9b5b7-cef3-4fc8-8317-17fbe3556012

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PseudoCoefficientUpqTrivial
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAdmOnOfFiniteDimensional
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IrreducibleUnitaryAdmissible
import Definitions.hex_64.hex_38.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteCoefficientsAnalytic
import Definitions.hex_8e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CharacterRegularityFiniteLength
import Definitions.hex_5e.hex_58.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacterSUTrivialTwo
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d3.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KTypesAboveOfDsClass
import Definitions.hex_44.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableEmbeddingEquiv
import Definitions.hex_0e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdmissibleUnitaryKFiniteStatement
import Definitions.hex_f7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IrreducibleAdmissibleFiniteLengthStatement
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesCharacterFormula
import Theorems.hex_e9.hex_46.Thm_GlobalTheory_DSCharLowest_isDS_of_cone
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_7f.hex_fb.Thm_Formalism_IndefR_FWT_RhoIs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_77.hex_96.Thm_GlobalTheory_HCChar_isInducing_matCoord
import Theorems.hex_76.hex_48.Thm_GlobalTheory_Orb_IsCharFn_of_isUnitEquiv
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_77.hex_9c.Thm_GlobalTheory_Orb_IsPseudoCoeff_of_isUnitEquiv
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_1a.hex_31.Thm_GlobalTheory_RealInd_IsIndModel_unique
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_fc.hex_26.Thm_GlobalTheory_T_admissible_unitary_K_finite
import Theorems.hex_01.hex_ad.Thm_GlobalTheory_T_irreducible_admissible_finite_length


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S GlobalTheory.RealInd
open GlobalTheory.Dec (IsSqIntIrr)
open GlobalTheory.Orb (ujMat ujRep IsUnitEquiv IsCharFn IsRegSS)
open GlobalTheory.HCChar GlobalTheory.Published GlobalTheory.LowestKTypeDetermines
open GlobalTheory GlobalTheory.DSCharLowest
namespace GlobalTheory.DSCharLowest
theorem _root_.solution : GlobalTheory.Published.IrreducibleUnitaryAdmissible →
    GlobalTheory.Published.KFiniteCoefficientsAnalytic → GlobalTheory.Published.CharacterRegularityFiniteLength →
    GlobalTheory.Published.DiscreteSeriesCharacterOfParameter → GlobalTheory.Dec.DSUnique → GlobalTheory.Published.DiscreteSeriesCharacter := by
  intro hadm han hreg hpar huniq n ε μ _ V _ _ _ lam σ hl hσ hU
  have hA : IsAdmRep ε σ := GlobalTheory.T.admissible_unitary_K_finite.1 hadm n ε V σ hU hσ.2.2.2.1
  have hF := (GlobalTheory.T.irreducible_admissible_finite_length han n ε V σ ⟨hσ.2.1, hA, hσ.2.2.2.1⟩).2
  obtain ⟨Θ, hΘ⟩ := hreg n ε μ V σ hA hF
  obtain ⟨V₀, _, _, _, σ₀, h₀, h1, h2, Θ₀, hΘ₀, hval⟩ := hpar n ε μ lam hl
  obtain ⟨T, hT⟩ := huniq n ε lam V₀ σ₀ V σ hl (isDS_of_cone hl h₀ h1 h2) hσ
  have he : IsUnitEquiv (ujRep h₀.2.2.1) (ujRep hU) := ⟨T, fun g v => hT _ g.2 v⟩
  refine ⟨Θ, hΘ, fun θ hθ => ?_⟩
  rw [← hval θ hθ]
  exact IsCharFn.unique isInducing_matCoord hΘ.1 (hΘ₀.of_isUnitEquiv he) hθ
end GlobalTheory.DSCharLowest
