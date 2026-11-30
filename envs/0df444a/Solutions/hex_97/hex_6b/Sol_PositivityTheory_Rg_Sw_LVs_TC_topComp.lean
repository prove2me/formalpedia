-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.TC.topComp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T04:16:26.955904+00:00
-- url     : https://prove2.me/submissions/dcb3b463-5974-4687-acbc-c38c225e50d4

import Mathlib
import Definitions.hex_98.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopCompB
import Definitions.hex_3f.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopCompC
import Definitions.hex_c6.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCCalc
import Definitions.hex_df.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCBlock
import Definitions.hex_ed.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopComp
import Theorems.hex_c2.hex_ed.Thm_PositivityTheory_Rg_Sw_LVs_TC_topComp_of
import Theorems.hex_c1.hex_c7.Thm_PositivityTheory_Rg_Sw_LVs_TC_detDBlock_of
import Theorems.hex_c1.hex_1f.Thm_PositivityTheory_Rg_Sw_LVs_TC_iterAffine
import Theorems.hex_f0.hex_6f.Thm_PositivityTheory_Rg_Sw_LVs_TC_iterNested
import Theorems.hex_76.hex_cc.Thm_PositivityTheory_Rg_Sw_LVs_TC_iterSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.TC
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.LVs.TC
theorem _root_.solution : TopComp := topComp_of iterAffine (detDBlock_of iterAffine iterSymm iterNested)
end PositivityTheory.Rg.Sw.LVs.TC
