-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PSumH.vCAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:08:19.446131+00:00
-- url     : https://prove2.me/submissions/bed6593b-2449-433b-b1ed-3b46c9e6b15e

import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_bf.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_TrMulComm
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_64.hex_80.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousEmbInf
import Theorems.hex_0c.hex_5f.Thm_PositivityTheory_Rg_BcB_CG_PSumH_veryCusp_add
import Theorems.hex_6b.hex_22.Thm_PositivityTheory_Rg_BcB_CG_PSumH_slice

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
theorem _root_.solution {φ ψ : GA E n → ℂ} (hφ : IsTest φ) (hψ : IsTest ψ) (v : InfinitePlace E) (h₁ : VCAt v φ)
    (h₂ : VCAt v ψ) : VCAt v fun x => φ x + ψ x := fun g hg =>
  veryCusp_add (slice hφ.cont hφ.supp v g hg).1 (slice hφ.cont hφ.supp v g hg).2
    (slice hψ.cont hψ.supp v g hg).1 (slice hψ.cont hψ.supp v g hg).2 (h₁ g hg) (h₂ g hg)
end PositivityTheory.Rg.BcB.CG.PSumH
