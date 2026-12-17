-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.LocComm.isCompact_iwGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:29:04.772624+00:00
-- url     : https://prove2.me/submissions/feddd46f-2014-4cac-941a-83a69462fda7

import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_d1.Thm_GlobalTheory_BcSpehCompare_isCompact_KGL
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KGL
import Theorems.hex_e5.hex_cc.Thm_GlobalTheory_CompanionTheory_IwLevels_iwGL_le_KGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_c4.hex_41.Thm_GlobalTheory_Orb_SplitAt_isOpen_iwahori
import Theorems.hex_4e.hex_35.Thm_GlobalTheory_SatInd_isCompact_KGL
import Theorems.hex_8a.hex_09.Thm_GlobalTheory_SmGL_IwahoriOnto_isOpen_iwahori
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.LocComm
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {m : ℕ} {w : Pl E}
namespace PositivityTheory.Rg.BcB.F.LocComm
theorem _root_.solution : IsCompact (iwGL m w : Set (GLw m w)) :=
  (GlobalTheory.CompanionTheory.IwLevels.isCompact_KGL w m).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (GlobalTheory.SmGL.IwahoriOnto.isOpen_iwahori _ _)) (GlobalTheory.CompanionTheory.IwLevels.iwGL_le_KGL w m)
end PositivityTheory.Rg.BcB.F.LocComm
