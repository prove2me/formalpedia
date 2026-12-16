-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.E1.growthJ_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:30:47.346839+00:00
-- url     : https://prove2.me/submissions/7b8ba832-2be9-4315-ab49-09480312a62f

import Definitions.hex_b6.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_KernelDiagonalIntegrableHolds
import Definitions.hex_ae.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_EllFormula2J
import Definitions.hex_7a.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_GrowthOut
import Theorems.hex_71.hex_c8.Thm_PositivityTheory_Rg_BcB_CV_ellFormula2J
import Theorems.hex_be.hex_b1.Thm_PositivityTheory_Rg_BcB_E1_growthJ_of_ell


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E1
namespace PositivityTheory.Rg.BcB.E1
theorem _root_.solution : GrowthJ := growthJ_of_ell PositivityTheory.Rg.BcB.CV.ellFormula2J
end PositivityTheory.Rg.BcB.E1
