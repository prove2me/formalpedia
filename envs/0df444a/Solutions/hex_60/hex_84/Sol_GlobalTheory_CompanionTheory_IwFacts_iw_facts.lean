-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwFacts.iw_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:46:17.826615+00:00
-- url     : https://prove2.me/submissions/9a7d4fea-566a-4301-954a-8b5136f83f82

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_bb.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactSupportDcos
import Theorems.hex_c6.hex_55.Thm_GlobalTheory_CompanionTheory_IwFacts_thetaGL_mem_KGL
import Theorems.hex_54.hex_64.Thm_GlobalTheory_CompanionTheory_IwFacts_thetaGL_mem_iwGL
import Theorems.hex_57.hex_5a.Thm_GlobalTheory_CompanionTheory_IwFacts_isCompact_support_dcos
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_24.hex_cc.Thm_GlobalTheory_CompanionTheory_IwLevels_KGL_eq_KO
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KGL
import Theorems.hex_e5.hex_cc.Thm_GlobalTheory_CompanionTheory_IwLevels_iwGL_le_KGL
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CompanionTheory_IwLevels_relIndex_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c4.hex_41.Thm_GlobalTheory_Orb_SplitAt_isOpen_iwahori
import Theorems.hex_8a.hex_09.Thm_GlobalTheory_SmGL_IwahoriOnto_isOpen_iwahori
import Theorems.hex_c5.hex_53.Thm_GlobalTheory_UnitLemma_StabIndex_relIndex_ne_zero
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_5d.hex_b5.Thm_ReciprocityTheory_GeometryOfNumbersTheory_IsFrame_relIndex_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.CuspRep
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwFacts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.IwFacts
theorem _root_.solution : P_iw_facts := by
  intro E _ _ _ w hw a t
  have hth : thL a w = thetaGL a (cj w) := by
    unfold thL
    rw [if_neg hw]
  have hKo : IsOpen (GlobalTheory.LFun.KGL w a : Set (GLw a w)) := by
    rw [GlobalTheory.CompanionTheory.IwLevels.KGL_eq_KO]
    exact GlobalTheory.SplitFlip.isOpen_KO
  have hKc := GlobalTheory.CompanionTheory.IwLevels.isCompact_KGL w a
  have hIo : IsOpen (iwGL a w : Set (GLw a w)) :=
    GlobalTheory.SmGL.IwahoriOnto.isOpen_iwahori (w.adicCompletion E) (Fin a)
  have hIK := GlobalTheory.CompanionTheory.IwLevels.iwGL_le_KGL w a
  refine ⟨hKo, hKc, fun k hk => ?_, ⟨hIo, hIK, fun k hk => ?_⟩, ⟨hIo, hIK, fun k hk => hk⟩,
    GlobalTheory.CompanionTheory.IwLevels.relIndex_ne_zero hIo hKc, isCompact_support_dcos w a t⟩
  · rw [hth]
    exact thetaGL_mem_KGL w a hk
  · rw [hth]
    exact thetaGL_mem_iwGL w a hk
end GlobalTheory.CompanionTheory.IwFacts
