-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Ex0.BadInertP.cnd_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:54:47.688384+00:00
-- url     : https://prove2.me/submissions/78d95c21-ef17-40f8-b5e3-6c9e20387894

import Definitions.hex_ca.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BadEx2
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_3f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_BadInert
import Theorems.hex_68.hex_19.Thm_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_iff_of_ite_eq
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_BCT_StTwLevel_lev_eq
import Theorems.hex_19.hex_13.Thm_GlobalTheory_BCT_StTwLevel_lev_hecke
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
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
theorem _root_.solution {w : Pl E} (hw : ¬ IsSplitAt w) (n m : ℕ) {k : GLw n w} (hk : k ∈ GlobalTheory.PrincCong.congSub w n m)
    (y : GLw n w) : (Cnd n m w (k * y) ↔ Cnd n m w y) ∧ (Cnd n m w (y * k) ↔ Cnd n m w y) := by
  have hl := (GlobalTheory.BCT.StTwLevel.lev_hecke hw n m).2 k hk y
  rw [← GlobalTheory.BCT.StTwLevel.lev_eq n m] at hl
  exact ⟨iff_of_ite_eq hl.1, iff_of_ite_eq hl.2⟩
end PositivityTheory.Rg.BcB.F.Ex0.BadInertP
