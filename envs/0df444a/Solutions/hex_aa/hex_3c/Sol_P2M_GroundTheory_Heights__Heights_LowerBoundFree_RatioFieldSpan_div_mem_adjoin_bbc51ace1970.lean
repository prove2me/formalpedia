-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_RatioFieldSpan_div_mem_adjoin_bbc51ace1970
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:19:51.790902+00:00
-- url     : https://prove2.me/submissions/9b47c888-ff7e-4e6e-9478-7253e8876caf

import Mathlib
import Definitions.hex_2b.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsRatioFieldSpan
import Definitions.hex_c3.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PRatioFieldSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
variable {F M : Type} [Field F] [Field M] [Algebra F M]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
theorem _root_.solution {I : Type} (u : I → M) (v : M) {x : M}
    (hx : x ∈ Submodule.span F (Set.range u)) :
    x / v ∈ IntermediateField.adjoin F (Set.range fun i => u i / v) := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i, rfl⟩ := h
    exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [add_div]
    exact add_mem hx hy
  | smul a x _ hx =>
    rw [Algebra.smul_def, mul_div_assoc]
    exact mul_mem (IntermediateField.algebraMap_mem _ a) hx
end GroundTheory.Heights₂.Heights.LowerBoundFree.RatioFieldSpan
