-- Prove2me | solution 1 for GlobalTheory.Chamber.ResM.rt_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:28:07.076988+00:00
-- url     : https://prove2.me/submissions/136c929a-96f4-416d-b8cb-4fd2f05a3b0f

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRootInvolutionParabolicStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionEraseRootFormulaStatement
import Definitions.hex_f9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GramRootDeterminantEraseStatement
import Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Chamber Finset
open scoped InnerProductSpace ContDiff Classical
noncomputable section
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ResM
variable {k : ℕ}
namespace GlobalTheory.Chamber.ResM
theorem _root_.solution {W : Finset (SV k)} {u u' : SV k} (hu : u ∉ W) (hu' : u' ∉ W) (h : vec u + vec u' ∈ aP W) :
    rt (insert u' W) u' = - rt (insert u W) u := by
  have hy : pr W (vec u + vec u') = vec u + vec u' := Submodule.starProjection_eq_self_iff.2 h
  rw [map_add] at hy
  simp only [rt, wt, erase_insert hu, erase_insert hu']
  rw [neg_sub, sub_eq_sub_iff_add_eq_add, hy, add_comm]
end GlobalTheory.Chamber.ResM
