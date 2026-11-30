-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.LVs.TC.g_mX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-25T12:20:36.53164+00:00
-- url     : https://prove2.me/submissions/11c6ee72-ee5e-4dee-910b-79e26e296cc8

import Mathlib
import Definitions.hex_98.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopCompB
import Definitions.hex_3f.hex_51.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopCompC
import Definitions.hex_c6.hex_09.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCCalc
import Definitions.hex_df.hex_b8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCBlock
import Definitions.hex_ed.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TopComp
import Theorems.hex_84.hex_e0.Thm_PositivityTheory_Rg_Sw_LVs_TC_cm_inv
import Theorems.hex_15.hex_53.Thm_PositivityTheory_Rg_Sw_LVs_TC_cm_mul_cmI
import Theorems.hex_13.hex_7b.Thm_PositivityTheory_Rg_Sw_LVs_TC_rotL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.Rg.Sw.LVs.TC.rotL_apply



set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.LVs.TC
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.LVs.TC
theorem _root_.solution (g : M2 n) (P Q R S : Matrix (Fin n) (Fin n) ℂ) :
    g * mX (1 + P) Q R (1 + S) = g + g * (Cm n * fromBlocks P Q R S * CmI n) := by
  have h : fromBlocks (1 + P) Q R (1 + S) = (1 : M2 n) + fromBlocks P Q R S := by
    rw [← fromBlocks_one, fromBlocks_add]
    simp
  simp only [mX, cm_inv, h, mul_add, add_mul, mul_one, cm_mul_cmI]
end PositivityTheory.Rg.Sw.LVs.TC
