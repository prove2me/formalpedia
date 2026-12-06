-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.haar_of_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:52:15.970221+00:00
-- url     : https://prove2.me/submissions/14244bb8-15ce-4857-8356-7cab2944d6ee

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_13.hex_2d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSplit
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PCompat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Measure Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E
open PositivityTheory.RgTw (G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
attribute [local instance] lc_G sc_G lc_GLf sc_GLf t2_GL_finite_adeles
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
attribute [local instance] borelSpaceH
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution (D : Dom E a b) : IsHaarMeasure D.μ :=
  haveI := D.haar.2.2.2
  { toIsFiniteMeasureOnCompacts := isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure
    toIsMulLeftInvariant := D.haar.1
    toIsOpenPosMeasure := D.haar.2.2.1 }
end PositivityTheory.Rg.BcB.CG
