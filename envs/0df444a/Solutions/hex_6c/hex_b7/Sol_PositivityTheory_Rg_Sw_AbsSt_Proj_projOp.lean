-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.projOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:05:02.705357+00:00
-- url     : https://prove2.me/submissions/4b906ae7-bf2f-418f-8bc1-92987dbf275a

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Theorems.hex_b2.hex_a0.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_projOp_of
import Theorems.hex_d3.hex_2c.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kIso
import Theorems.hex_93.hex_89.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_repKer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
theorem _root_.solution (hI : Iwa) (hM : Mult) : ProjOp := projOp_of kIso repKer hI hM
end PositivityTheory.Rg.Sw.AbsSt.Proj
