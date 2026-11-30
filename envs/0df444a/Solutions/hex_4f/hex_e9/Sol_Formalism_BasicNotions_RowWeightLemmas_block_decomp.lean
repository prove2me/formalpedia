-- Prove2me | solution 1 for Formalism.BasicNotions.RowWeightLemmas.block_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:00:28.998439+00:00
-- url     : https://prove2.me/submissions/a82f48f4-5b2f-455f-b6ae-8f9be41ebf2a

import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_2f.hex_54.Def_Formalism_LocalToGlobal_Columns_LocWLemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.BasicNotions.RowWeightLemmas
namespace Formalism.BasicNotions.RowWeightLemmas
theorem _root_.solution (R : Ranks) (i r : ℕ) (hk : R.k ≤ r) (hr : r < R.N i) :
    ∃ q s, q < i ∧ s < R.t + 1 ∧ r = R.k + q * (R.t + 1) + s := by
  refine ⟨(r - R.k) / (R.t + 1), (r - R.k) % (R.t + 1), ?_, Nat.mod_lt _ (by omega), ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by omega)]
    unfold Ranks.N at hr
    omega
  · have := Nat.div_add_mod (r - R.k) (R.t + 1)
    rw [Nat.mul_comm] at this
    omega
end Formalism.BasicNotions.RowWeightLemmas
