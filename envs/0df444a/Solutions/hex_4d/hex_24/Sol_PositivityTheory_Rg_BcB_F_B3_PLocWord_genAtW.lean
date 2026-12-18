-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.B3.PLocWord.genAtW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:00:32.325979+00:00
-- url     : https://prove2.me/submissions/6f5ecb72-3542-43b8-bd46-8cfc4f18fd75

import Definitions.hex_b0.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_WordIdAt
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_76.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_DoubleSumFinprodFactor
import Definitions.hex_23.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_WordFrameBounds_PLocWord
import Theorems.hex_e1.hex_d0.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_adj
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_3f.hex_ff.Thm_Formalism_FourierDecayAlt_P_LEx1_adj
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_ef.Thm_Formalism_FourierDecayAlt_P_LEx2_adj
import Theorems.hex_c5.hex_78.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B3
import Theorems.hex_17.hex_93.Thm_Formalism_RepresentationBoundsCohomology_ringDataObjects_idem
import Theorems.hex_4c.hex_6d.Thm_GlobalTheory_CompanionTheory_CptSobProof_Van_rw
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_71.hex_19.Thm_PositivityTheory_Rg_BcB_F_LocComm_adj_m
import Theorems.hex_71.hex_45.Thm_PositivityTheory_Rg_BcB_F_LocComm_gen_m
import Theorems.hex_53.hex_2e.Thm_PositivityTheory_Rg_BcB_F_LocComm_generator_first_levi_position
import Theorems.hex_96.hex_5d.Thm_PositivityTheory_Rg_BcB_F_LocComm_lfStar_idem
import Theorems.hex_7f.hex_4c.Thm_PositivityTheory_Rg_BcB_F_PSeen_notGood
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
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcN.F2
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.B3
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.B3.PLocWord
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (d : LocData E n)
namespace PositivityTheory.Rg.BcB.F.B3.PLocWord
theorem _root_.solution {a : ℕ} {ha : a ≤ n} {w : Pl E} (hw : w ∈ d.B) {L : LM d.kap a (n - a)} (hL : d.IsGen a ha L) :
    AtW d w L (d.eL a) ∧ AtW d w L.adj (d.eL a) := by
  have hs : L.s w = idem (d.lev a w) := by
    rcases LocComm.generator_first_levi_position d hL w with h | ⟨h, -⟩
    · exact h
    · exact absurd h (PSeen.notGood d hw)
  refine ⟨⟨fun _ => by rw [LocComm.gen_m d hL], fun _ => hs⟩, ⟨fun _ => by rw [LocComm.adj_m d hL], fun _ => ?_⟩⟩
  show lfStar (L.s w) = idem (d.lev a w)
  rw [hs, LocComm.lfStar_idem]
end PositivityTheory.Rg.BcB.F.B3.PLocWord
