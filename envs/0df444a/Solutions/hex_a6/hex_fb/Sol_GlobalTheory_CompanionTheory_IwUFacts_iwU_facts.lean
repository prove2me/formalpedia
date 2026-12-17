-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IwUFacts.iwU_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:10:40.334482+00:00
-- url     : https://prove2.me/submissions/c2dbc9d5-fa85-4e63-b2b8-fe31655f30a6

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_51.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCj
import Theorems.hex_1d.hex_33.Thm_GlobalTheory_CompanionTheory_IwUFacts_continuous_cj
import Theorems.hex_ee.hex_14.Thm_Formalism_FourierDecayAlt_P_A5x5_relIndex_ne_zero
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_b9.hex_9a.Thm_Formalism_LFunctionChainParameters_slopeLatticeData_relIndex_ne_zero
import Theorems.hex_d2.hex_6a.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KL
import Theorems.hex_93.hex_17.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_support_fU
import Theorems.hex_ea.hex_89.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_KL
import Theorems.hex_be.hex_25.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_iwU
import Theorems.hex_4b.hex_a7.Thm_GlobalTheory_CompanionTheory_IwLevels_iwU_le_KL
import Theorems.hex_d2.hex_e0.Thm_GlobalTheory_CompanionTheory_IwLevels_relIndex_ne_zero
import Theorems.hex_3e.hex_f6.Thm_GlobalTheory_KapOrb_CptInt_continuous_cj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwUFacts
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.IwUFacts
theorem _root_.solution : P_iwU_facts := by
  intro E _ _ _ w hw n b hb ϖ l
  have hc : Continuous (cj w) := continuous_cj w
  exact ⟨GlobalTheory.CompanionTheory.IwLevels.isOpen_KL n w, GlobalTheory.CompanionTheory.IwLevels.isCompact_KL hw n hc,
    ⟨GlobalTheory.CompanionTheory.IwLevels.isOpen_iwU n w b, GlobalTheory.CompanionTheory.IwLevels.iwU_le_KL n w b hb.1, fun k hk => hk⟩,
    GlobalTheory.CompanionTheory.IwLevels.relIndex_ne_zero (GlobalTheory.CompanionTheory.IwLevels.isOpen_iwU n w b)
      (GlobalTheory.CompanionTheory.IwLevels.isCompact_KL hw n hc),
    GlobalTheory.CompanionTheory.IwLevels.isCompact_support_fU hw n b ϖ l hc⟩
end GlobalTheory.CompanionTheory.IwUFacts
