-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G8.adeleqof_pFin_thetaGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T22:48:05.522528+00:00
-- url     : https://prove2.me/submissions/06582e78-8cba-44e0-bc42-f4ff63fb7276

import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_7a.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_PAdelEqOf
import Theorems.hex_c4.hex_00.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_PhiU
import Theorems.hex_d1.hex_3e.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_map_thetaR
import Theorems.hex_f9.hex_2b.Thm_PositivityTheory_Rg_BcB_G8_adeleqof_pFin_conj
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_3e.hex_ad.Thm_PositivityTheory_Rg_BcB_G8_thetaGL_eq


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
theorem _root_.solution (g : GA E n) :
    GeneralLinearGroup.map (pFin E) (thetaGL n (conjAd E) g) = thF E n (GeneralLinearGroup.map (pFin E) g) := by
  rw [thF, thetaGL_eq, thetaGL_eq, map_mul, map_mul, map_inv, adeleqof_map_PhiU,
    adeleqof_map_thetaR (pFin E) (conjAd E) _ adeleqof_pFin_conj]
end PositivityTheory.Rg.BcB.G8
