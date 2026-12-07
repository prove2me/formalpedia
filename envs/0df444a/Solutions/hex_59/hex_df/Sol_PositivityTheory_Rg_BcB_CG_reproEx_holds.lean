-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.reproEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:13:22.377848+00:00
-- url     : https://prove2.me/submissions/9428c6c9-9071-487a-b64f-d0645f395bc7

import Definitions.hex_a9.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PRepro
import Definitions.hex_8b.hex_7b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveFinal
import Definitions.hex_0e.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_HasInfCharGLIff
import Definitions.hex_18.hex_23.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_ReproOf
import Theorems.hex_9b.hex_58.Thm_PositivityTheory_RgBcC_Bridge_bridge
import Theorems.hex_55.hex_c4.Thm_PositivityTheory_RgBcC_wave_existence_speed_multiplicity
import Theorems.hex_89.hex_9c.Thm_PositivityTheory_Rg_BcB_CG_reproEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
namespace PositivityTheory.Rg.BcB.CG
theorem _root_.solution : ReproEx :=
  reproEx PositivityTheory.RgBcC.wave_existence_speed_multiplicity.2.2.1 PositivityTheory.RgBcC.wave_existence_speed_multiplicity.2.2.2 PositivityTheory.RgBcC.Bridge.bridge
end PositivityTheory.Rg.BcB.CG
