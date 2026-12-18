-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Ex0.BadInertP.match_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:29:34.32796+00:00
-- url     : https://prove2.me/submissions/b8ab6884-ac33-41d5-bc4d-95a700198063

import Definitions.hex_ca.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BadEx2
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_3f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_BadInert
import Theorems.hex_1f.hex_f3.Thm_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_delta_inert
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_de.hex_04.Thm_GlobalTheory_BCT_StTwLevel_clSum_const_mul
import Theorems.hex_92.hex_44.Thm_GlobalTheory_BCT_StTwLevel_stTw2_const_mul
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.F.Ex0
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.BcB.F.Ex0.BadInertP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.F.Ex0.BadInertP
theorem _root_.solution {w : Pl E} (hw : ¬ IsSplitAt w) {n a b : ℕ} (μ : (w.adicCompletion E)ˣ →* ℂˣ) {f F0 : UL n w → ℂ}
    {Φ0 : GLw a w × GLw b w → ℂ} (r : ℂ) (hM : GlobalTheory.BCT.Match n a b w 1 F0 Φ0) (hf : f = fun x => r * F0 x) :
    GlobalTheory.BCT.Match n a b w μ f (fun y => r * Φ0 y) := by
  intro Q₁ Q₂ m₁ m₂ d₁ d₂ hs c₁ c₂
  rw [GlobalTheory.BCT.StTwLevel.stTw2_const_mul, hM Q₁ Q₂ m₁ m₂ d₁ d₂ hs c₁ c₂, delta_inert hw μ 1, hf]
  unfold GlobalTheory.BCT.kapOrb
  rw [GlobalTheory.BCT.StTwLevel.clSum_const_mul]
  ring
end PositivityTheory.Rg.BcB.F.Ex0.BadInertP
