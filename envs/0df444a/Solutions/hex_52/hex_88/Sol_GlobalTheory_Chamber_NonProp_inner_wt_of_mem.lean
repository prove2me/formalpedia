-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.inner_wt_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:01.935008+00:00
-- url     : https://prove2.me/submissions/d1d2d40d-1ef7-474f-b89e-0096181229fa

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
import Theorems.hex_ed.hex_79.Thm_GlobalTheory_Chamber_NonProp_wt_mem_orth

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
theorem _root_.solution {T : Finset (SV k)} (u : SV k) {x : A0 k} (hx : x ∈ aP T) : ⟪wt T u, x⟫_ℝ = 0 :=
  Submodule.inner_left_of_mem_orthogonal hx (wt_mem_orth T u)
end GlobalTheory.Chamber.NonProp
