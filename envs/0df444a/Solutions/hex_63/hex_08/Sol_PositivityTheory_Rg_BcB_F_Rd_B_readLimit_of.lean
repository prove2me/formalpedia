-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rd.B.readLimit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:05:11.722377+00:00
-- url     : https://prove2.me/submissions/c1ea4f48-7e64-4ac5-9210-34d555547901

import Definitions.hex_be.hex_cd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_ReadLimit
import Definitions.hex_c8.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PackOf
import Definitions.hex_9c.hex_31.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_FaceMapCompSuccAboveCastSucc
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_d6.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbK
import Definitions.hex_42.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbC
import Definitions.hex_3d.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbConv
import Definitions.hex_6a.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LimitbAlg
import Definitions.hex_5e.hex_69.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_GelfandValueContinuity_FinSt
import Definitions.hex_3b.hex_ed.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_Limitb
import Theorems.hex_29.hex_fd.Thm_PositivityTheory_Rg_BcB_F_Rd_B_readLimit_main
import Theorems.hex_b3.hex_65.Thm_PositivityTheory_Rg_BcB_F_Rd_B_convMulSt_holds
import Theorems.hex_b1.hex_c4.Thm_PositivityTheory_Rg_BcB_F_Rd_B_finSt
import Theorems.hex_cc.hex_14.Thm_PositivityTheory_Rg_BcB_F_Rd_B_realise
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.SpectralAccumulation
open PositivityTheory.RgTw (Mat G)
open scoped Classical
attribute [local instance] PositivityTheory.Rg.BcB.F.borelG PositivityTheory.Rg.BcB.F.borelF borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd PositivityTheory.Rg.BcB.F.Rd.B
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rd
namespace PositivityTheory.Rg.BcB.F.Rd.B
theorem _root_.solution (e2 : PositivityTheory.Rg.BcB.E.E2) (pk : Pack) (ef : EFinal) (av : ActVal) (fh : FinHecke) (vc : ValCont)
    (ic : InfConv) (il : InfLim) (re : ReproEx) (tm : TensMul) (bo : BlockOperatorsProductAdjoint) (bw : BlockWordOperators) (bs : BlockLinearCombinations)
    (aw : AdjWords) : ReadLimit :=
  readLimit_main pk ef av fh vc ic il re bo convMulSt_holds finSt (realise e2 tm bo bw bs aw)
end PositivityTheory.Rg.BcB.F.Rd.B
