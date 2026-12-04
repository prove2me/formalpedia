-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.opEx_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:07:21.159596+00:00
-- url     : https://prove2.me/submissions/4aa62300-a183-4755-8e7f-deb46c17deb3

import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_9c.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_FaceMapCompSuccAboveCastSucc
import Definitions.hex_c3.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_CutTrDZero
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_fd.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
attribute [local instance] borelH
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution (h : RatProper) (h1 : OpExA) (h2 : OpAdj) (h3 : OpMul) : F.OpEx := by
  intro E _ _ _ a b D ι _
  refine ⟨fun Φ hΦ => h1 (ctx h D) ι Φ hΦ, fun Φ₁ Φ₂ T₁ T₂ a1 a2 b1 b2 => ?_⟩
  obtain ⟨c1, c2⟩ := h3 (ctx h D) ι Φ₁ Φ₂ T₁ T₂ a1 a2 b1 b2
  exact ⟨c1, c2, h2 (ctx h D) ι Φ₁ T₁ a1 b1⟩
end PositivityTheory.Rg.BcB.E1
