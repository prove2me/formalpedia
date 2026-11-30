-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.genCore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:25:44.088132+00:00
-- url     : https://prove2.me/submissions/6c6e4345-f5d1-47a4-a422-6aa32c174471

import Definitions.hex_d0.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreP
import Definitions.hex_7f.hex_b7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_IEqOfSL
import Definitions.hex_29.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TsGenCOf
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_TsGen
import Definitions.hex_46.hex_85.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRightCAlt
import Definitions.hex_cd.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FarRight
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Definitions.hex_7e.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BasisM
import Definitions.hex_91.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenTop
import Theorems.hex_6c.hex_b7.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_projOp
import Theorems.hex_d7.hex_f7.Thm_PositivityTheory_Rg_Sw_AbsSt_basis
import Theorems.hex_fc.hex_c5.Thm_PositivityTheory_Rg_Sw_AbsSt_farRightC
import Theorems.hex_12.hex_2e.Thm_PositivityTheory_Rg_Sw_AbsSt_genCore_of
import Theorems.hex_06.hex_61.Thm_PositivityTheory_Rg_Sw_AbsSt_tsGenC_of
import Theorems.hex_5d.hex_75.Thm_PositivityTheory_Rg_Sw_AbsSt_tsbFacts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : Iwa → CayleyBlocksInvertible → KAK → Mult → SecZero → DerivativeVacuumDilations → CycSec → HolParam → Glue → LC → GenCore :=
  fun hI hD hK hM hS hDF hC hH hG hLC =>
    genCore_of (Proj.projOp hI hM) (tsGenC_of hD hK hM hS hDF hH hLC tsbFacts) (basis hI hD hM hC hH)
      (farRightC hI hD hM hH) hS hLC hH hG
end PositivityTheory.Rg.Sw.AbsSt
