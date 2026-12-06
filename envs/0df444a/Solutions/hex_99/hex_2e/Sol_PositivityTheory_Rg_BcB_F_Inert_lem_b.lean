-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Inert.lem_b
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:06:42.991599+00:00
-- url     : https://prove2.me/submissions/e291feb7-c803-40b7-85de-c6c2069b212b

import Definitions.hex_c8.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_UnifOfP
import Definitions.hex_fe.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertFrames_SatUniqA
import Definitions.hex_fb.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LemA
import Theorems.hex_d2.hex_56.Thm_PositivityTheory_Rg_BcB_F_Inert_satUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Inert
theorem solution : SatUniq := by
  exact satUniq
