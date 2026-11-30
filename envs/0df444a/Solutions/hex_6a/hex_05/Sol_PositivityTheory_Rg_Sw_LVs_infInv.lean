-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.infInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:34:06.327278+00:00
-- url     : https://prove2.me/submissions/d431dcaa-84a5-48cc-9983-54ff2ef94431

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_InfInvA
import Definitions.hex_42.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_IILeft
import Definitions.hex_fe.hex_a1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_DetOneAddSmulSingleSame
import Definitions.hex_ea.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivXZxSkew
import Definitions.hex_16.hex_af.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_InfInv
import Theorems.hex_08.hex_99.Thm_PositivityTheory_Rg_Sw_LVs_II_infInv_of
import Theorems.hex_1c.hex_e3.Thm_PositivityTheory_Rg_Sw_LVs_II_cDiff
import Theorems.hex_a3.hex_61.Thm_PositivityTheory_Rg_Sw_LVs_II_lawDeriv
import Theorems.hex_d5.hex_01.Thm_PositivityTheory_Rg_Sw_LVs_II_leftDeriv
import Theorems.hex_26.hex_e2.Thm_PositivityTheory_Rg_Sw_LVs_II_ptId


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
namespace PositivityTheory.Rg.Sw.LVs
theorem _root_.solution : InfInv := II.infInv_of II.leftDeriv II.lawDeriv II.ptId II.cDiff
end PositivityTheory.Rg.Sw.LVs
