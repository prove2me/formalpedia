-- Prove2me | solution 1 for GlobalTheory.Chamber.NonProp.rt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:09:32.795924+00:00
-- url     : https://prove2.me/submissions/5157ea98-b88a-4aae-9512-3648ea9b94f8

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_0e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependent
import Theorems.hex_38.hex_e9.Thm_GlobalTheory_Chamber_NonProp_pr_mem
import Theorems.hex_88.hex_a3.Thm_GlobalTheory_Chamber_NonProp_vec_mem
import Theorems.hex_67.hex_b0.Thm_GlobalTheory_Chamber_vecSpan_mono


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
theorem _root_.solution {S : Finset (SV k)} {u : SV k} (hu : u ∈ S) : rt S u ∈ aP S :=
  sub_mem (vec_mem hu) (vecSpan_mono (Finset.erase_subset u S) (pr_mem _ _))
end GlobalTheory.Chamber.NonProp
