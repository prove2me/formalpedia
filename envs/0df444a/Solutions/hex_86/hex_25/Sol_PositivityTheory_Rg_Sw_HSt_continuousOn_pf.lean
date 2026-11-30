-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.HSt.continuousOn_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:23:03.37013+00:00
-- url     : https://prove2.me/submissions/477872ce-c1a0-4565-b444-a435de4cfc55

import Mathlib
import Definitions.hex_05.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_CruxSt
import Definitions.hex_16.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_AnalyticAtDet
import Definitions.hex_70.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_SecondCayleyBlockMulConjTransposeEq
import Definitions.hex_2e.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_AnalyticAtInverseFirstBlock
import Theorems.hex_99.hex_e5.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_det_comp
import Theorems.hex_76.hex_11.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_first_cayley_block
import Theorems.hex_b1.hex_9e.Thm_PositivityTheory_Rg_Sw_HSt_analyticAt_inverse_first_block
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.HSt
theorem _root_.solution : ContinuousOn (fun x : M2 n => (u1 x).det * (ub1 x).det) (Dom n) := by
  intro x hx
  have hd : x.det ≠ 0 := hx.1.ne_zero
  exact ((analyticAt_det_comp (analyticAt_first_cayley_block x)).mul (analyticAt_det_comp (analyticAt_inverse_first_block x hd))).continuousAt.continuousWithinAt
end PositivityTheory.Rg.Sw.HSt
