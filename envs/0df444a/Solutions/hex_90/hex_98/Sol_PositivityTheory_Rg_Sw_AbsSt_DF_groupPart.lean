-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.DF.groupPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:06.380653+00:00
-- url     : https://prove2.me/submissions/1f59f97d-8c32-40b9-a891-6f28df2923e2

import Mathlib
import Definitions.hex_9e.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_WeightFactorDilation
import Definitions.hex_c1.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_DenseCell
import Definitions.hex_ef.hex_c0.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GroupPart
import Theorems.hex_56.hex_e0.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_cell_dec
import Theorems.hex_9a.hex_f0.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_cell_mul
import Theorems.hex_40.hex_18.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_conj_cell
import Theorems.hex_a5.hex_3e.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_cont_dil
import Theorems.hex_dc.hex_ba.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dense_cell
import Theorems.hex_e0.hex_b0.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dil_mul
import Theorems.hex_d3.hex_2e.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dil_up
import Theorems.hex_d3.hex_33.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_dil_zero
import Theorems.hex_34.hex_85.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_up_mul
import Theorems.hex_85.hex_76.Thm_PositivityTheory_Rg_Sw_AbsSt_DF_weight_factor_dilation


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt.DF
theorem _root_.solution : GroupPart := by
  intro n X a ha
  exact ⟨dil_mul ha, dil_zero ha, dil_up ha, cont_dil ha, fun y hy s => up_mul hy (dil_up ha s), cell_dec,
    fun g b hg h => conj_cell ha g b hg h, fun y hy s => cell_mul ha y hy s, dense_cell,
    fun p q e h => weight_factor_dilation ha p q e h⟩
end PositivityTheory.Rg.Sw.AbsSt.DF
