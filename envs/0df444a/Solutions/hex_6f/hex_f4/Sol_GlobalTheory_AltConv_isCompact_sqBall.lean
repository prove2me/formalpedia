-- Prove2me | solution 1 for GlobalTheory.AltConv.isCompact_sqBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:23:50.236368+00:00
-- url     : https://prove2.me/submissions/05a87cd5-237a-41f1-ad58-b8d329824c21

import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_e5.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitOneAddOfSq
import Theorems.hex_2b.hex_7b.Thm_GlobalTheory_AltConv_continuous_of_lie

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AltConv
open GroundTheory.Automorphic
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.AltConv
theorem _root_.solution (r : ℝ) : IsCompact (sqBall (E := E) (a := a) r) := by
  refine (isCompact_closedBall (0 : Lie E a) r).of_isClosed_subset ?_ fun y hy => ?_
  · exact (isClosed_le continuous_norm continuous_const).inter
      (isClosed_eq (continuous_of_lie.matrix_mul continuous_of_lie) continuous_const)
  · rw [mem_closedBall_zero_iff]; exact hy.1
end GlobalTheory.AltConv
