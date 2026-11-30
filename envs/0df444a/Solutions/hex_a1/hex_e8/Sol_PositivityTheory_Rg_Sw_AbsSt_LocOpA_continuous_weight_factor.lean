-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.LocOpA.continuous_weight_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:23:12.207273+00:00
-- url     : https://prove2.me/submissions/d1f8cf02-88b1-45d7-8493-ea05b5d00e52

import Mathlib
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_69.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpB
import Theorems.hex_a5.hex_ac.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_mR_ne
import Theorems.hex_83.hex_2d.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_det_first_block
import Theorems.hex_af.hex_cb.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_det_second_block
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_8b.hex_05.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_continuous_mR
import Theorems.hex_d8.hex_c9.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_first_block_ne_zero_group
import Theorems.hex_6f.hex_f2.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_det_second_cayley_block_ne
import Theorems.hex_06.hex_c1.Thm_PositivityTheory_Rg_Sw_AbsSt_LocOpA_inG_of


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
theorem _root_.solution (p q : ℕ) (e : ℤ) : Continuous (fun g : GR n => F0 p q e g) := by
  unfold F0 f0
  refine Continuous.mul (Continuous.zpow₀ (Continuous.matrix_det continuous_mR) e (fun g => Or.inl (det_mR_ne g))) ?_
  exact Continuous.mul (Continuous.zpow₀ continuous_det_first_block _ (fun g => Or.inl (det_first_block_ne_zero_group (inG_of g))))
    (Continuous.zpow₀ continuous_det_second_block _ (fun g => Or.inl (det_second_cayley_block_ne (inG_of g))))
end PositivityTheory.Rg.Sw.AbsSt.LocOpA
