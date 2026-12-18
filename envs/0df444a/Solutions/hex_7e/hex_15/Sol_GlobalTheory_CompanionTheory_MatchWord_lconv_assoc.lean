-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MatchWord.lconv_assoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T22:51:04.003869+00:00
-- url     : https://prove2.me/submissions/d8f7fb84-626e-4e1f-8634-e9504bcfc050

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_70.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingUnitOf
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
import Definitions.hex_fb.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactMaximalPairPlace
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Definitions.hex_b0.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingSplitOf
import Definitions.hex_7a.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingWordOf
import Theorems.hex_52.hex_bd.Thm_GlobalTheory_CompanionTheory_MatchWord_conv_assoc
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b8.hex_85.Thm_Formalism_UG_P_conv_assoc
import Theorems.hex_d5.hex_2d.Thm_GlobalTheory_BadShare_Basic_conv_assoc
import Theorems.hex_d2.hex_6a.Thm_GlobalTheory_CompanionTheory_IwLevels_isCompact_KL
import Theorems.hex_ea.hex_89.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_KL
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_CompanionTheory_SphLine_isCompact_KL
import Theorems.hex_e5.hex_70.Thm_GlobalTheory_CompanionTheory_SphLine_isOpen_KL
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_33.hex_b0.Thm_GlobalTheory_LocFinU_isCompact_KL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_Orb_conv_assoc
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
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open PositivityTheory.Rg.BcB.F.MLM (wordL wordU)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchWord
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.MatchWord
theorem _root_.solution (hE : Unr E) {w : Pl E} {f g k : UL n w → ℂ} (hf : IsHecke (KL n w) f) (hg : IsHecke (KL n w) g)
    (hk : IsHecke (KL n w) k) : lconv (lconv f g) k = lconv f (lconv g k) := by
  funext y
  exact conv_assoc (GlobalTheory.CompanionTheory.SphLine.isCompact_KL hE n w) (GlobalTheory.CompanionTheory.SphLine.isOpen_KL n w) hf hg hk y
end GlobalTheory.CompanionTheory.MatchWord
