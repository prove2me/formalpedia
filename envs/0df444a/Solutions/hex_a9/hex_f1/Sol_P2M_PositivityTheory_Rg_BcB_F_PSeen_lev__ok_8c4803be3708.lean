-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_BcB_F_PSeen_lev__ok_8c4803be3708
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:03:59.203634+00:00
-- url     : https://prove2.me/submissions/9f5bf778-713c-4320-b19c-8f13ce854d02

import Definitions.hex_95.hex_c5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SeenTr
import Definitions.hex_f3.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsCompactMaximalPairPlace
import Definitions.hex_ae.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PLocComm
import Definitions.hex_fa.hex_5d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PFinConv
import Definitions.hex_e7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_IsHeckeSmul
import Theorems.hex_7f.hex_01.Thm_PositivityTheory_Rg_BcB_F_PSeen_L_ok
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_33.hex_69.Thm_P2M_PositivityTheory_Rg_BcB_F_LocComm_isOpen_levelSubgroup__9d87321d6206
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.PSeen
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ} (d : LocData E n)
namespace PositivityTheory.Rg.BcB.F.PSeen
theorem _root_.solution (hd : d.Ok) {a : ℕ} (ha : a ≤ n) (w : Pl E) :
    IsOpen (d.lev₂ a w : Set (GLw a w × GLw (n - a) w)) ∧ d.lev₂ a w ≤ K2 a (n - a) w := by
  unfold LocData.lev₂
  split_ifs with h
  · exact L_ok d hd ha h
  · exact ⟨LocComm.isOpen_levelSubgroup' _ _ _, le_rfl⟩
end PositivityTheory.Rg.BcB.F.PSeen
