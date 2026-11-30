-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.inner_wt_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:25:36.709873+00:00
-- url     : https://prove2.me/submissions/c6934141-3dfb-4322-9119-40fc4047dd8b

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
import Theorems.hex_52.hex_88.Thm_GlobalTheory_Chamber_NonProp_inner_wt_of_mem
import Theorems.hex_38.hex_e9.Thm_GlobalTheory_Chamber_NonProp_pr_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.NonProp
variable {k : ℕ}
namespace GlobalTheory.Chamber.NonProp
theorem _root_.solution (T : Finset (SV k)) (u : SV k) : ⟪wt T u, vec u⟫_ℝ = ‖wt T u‖ ^ 2 := by
  have : vec u = wt T u + pr T (vec u) := by simp [wt]
  conv_lhs => rw [this]
  rw [inner_add_right, inner_wt_of_mem u (pr_mem T _), add_zero, real_inner_self_eq_norm_sq]
end GlobalTheory.Chamber.NonProp
