-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.continuous_det_second_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:48:17.868136+00:00
-- url     : https://prove2.me/submissions/86080a1d-ba2e-47c2-9b67-649753e4eb37

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_4f.hex_1f.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___8fbe507c2a74
import Theorems.hex_bd.hex_c9.Thm_P2M_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_toBlocks___eba3c12a1fde
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_8b.hex_05.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_mR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.LocOpA
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.LocOpA
theorem _root_.solution : Continuous (fun g : GR n => (u2 (mR g)).det) := by
  show Continuous fun g : GR n => (-(Complex.I • (mR g).toBlocks₂₁) + (mR g).toBlocks₂₂).det
  have h1 : Continuous fun g : GR n => (mR g).toBlocks₂₁ := continuous_toBlocks₂₁.comp continuous_mR
  have h2 : Continuous fun g : GR n => (mR g).toBlocks₂₂ := continuous_toBlocks₂₂.comp continuous_mR
  exact ((continuous_const (y := Complex.I)).smul h1 |>.neg.add h2).matrix_det
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
