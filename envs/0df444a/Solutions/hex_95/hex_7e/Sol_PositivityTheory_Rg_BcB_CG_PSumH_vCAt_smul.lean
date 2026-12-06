-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PSumH.vCAt_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:00:54.137479+00:00
-- url     : https://prove2.me/submissions/c4c1ed89-7684-4755-a31d-03de9d84bfa5

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Theorems.hex_a2.hex_31.Thm_PositivityTheory_Rg_BcB_CG_PSumH_veryCusp_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.PSumH
variable {n : ℕ}
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace PositivityTheory.Rg.BcB.CG.PSumH
theorem _root_.solution {φ : GA E n → ℂ} (c : ℂ) (v : InfinitePlace E) (h : VCAt v φ) : VCAt v fun x => c * φ x :=
  fun g hg => veryCusp_smul c (h g hg)
end PositivityTheory.Rg.BcB.CG.PSumH
