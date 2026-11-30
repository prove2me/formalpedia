-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.CK.analyticAt_determinant_power_zero_int
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T05:43:41.195222+00:00
-- url     : https://prove2.me/submissions/c53643bb-13c5-4a28-a0bf-c2b262d63f06

import Mathlib
import Definitions.hex_de.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_FderivDeterminantPowerCornerInt
import Definitions.hex_82.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_AnalyticAtDeterminantPowerZeroInt
import Theorems.hex_9c.hex_0d.Thm_PositivityTheory_Rg_Sw_LVs_CK_analyticAt_H
import Theorems.hex_d2.hex_66.Thm_PositivityTheory_Rg_Sw_LVs_CK_phiL_apply
import Theorems.hex_c6.hex_e7.Thm_PositivityTheory_Rg_Sw_LVs_CK_piL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Sw.LVs.CK.phiL_apply
attribute [local simp] PositivityTheory.Rg.Sw.LVs.CK.piL_apply



set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.CK
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}
namespace PositivityTheory.Rg.Sw.LVs.CK
theorem _root_.solution (N : ℕ) (t : ℤ) : AnalyticAt ℂ (H N t) 0 := analyticAt_H N t 0 (by simp)
end PositivityTheory.Rg.Sw.LVs.CK
