-- Prove2me | solution 1 for UpperTheory.BaseChangeIdentities.FrameWordIdentity.huhecke_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:34:15.866324+00:00
-- url     : https://prove2.me/submissions/f4c6b713-3a1e-4750-9e8a-75eeb67a6c8b

import Definitions.hex_a3.hex_a1.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeWordBounds_ChainSc
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Definitions.hex_4d.hex_af.Def_Development_AutomorphicArithmetic_Foundations_BaseChangeIdentities_FrameMatching_HeckeWordBounds_PHuhecke
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8c.hex_59.Thm_GlobalTheory_CompanionTheory_MatchWord_isHecke_hU
import Theorems.hex_ed.hex_d6.Thm_GlobalTheory_FiltrationEquivalenceRelation_IsPr_hw
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open UpperTheory.BaseChangeIdentities.FrameWordIdentity
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace _root_.UpperTheory.BaseChangeIdentities.FrameWordIdentity
theorem _root_.solution :
    HuHecke := by
  intro E _ _ _ n d hd w hw k
  have hU : UL n w = ⊤ := if_pos hw.1
  exact GlobalTheory.CompanionTheory.MatchWord.isHecke_hU d hd hU k
end _root_.UpperTheory.BaseChangeIdentities.FrameWordIdentity
