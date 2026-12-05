-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.adeleqof_cV_thetaA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:53:57.014851+00:00
-- url     : https://prove2.me/submissions/190e6a4f-7bc0-4bc6-a0f4-6f2439dbb00d

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_d1.hex_3e.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_thetaR
import Theorems.hex_c8.hex_35.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_cV_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open PositivityTheory.Rg.Tf.Loc (twConj)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.G8
theorem _root_.solution (v : InfinitePlace E) (g : GA E n) :
    GeneralLinearGroup.map (cV v) (thetaA E n g) = thetaR (starRingEnd ℂ) n (GeneralLinearGroup.map (cV v) g) :=
  adeleqof_map_thetaR (cV v) (conjAd E) (starRingEnd ℂ) (adeleqof_cV_conj v) n g
end PositivityTheory.Rg.BcB.G8
