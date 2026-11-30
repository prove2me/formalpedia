-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.log_a_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:08.901408+00:00
-- url     : https://prove2.me/submissions/88469490-7b29-4b48-90db-e5608acbade3

import Definitions.hex_34.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SortGetDSpec
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Theorems.hex_31.hex_e7.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_four_hundred_sixteen_le_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hX : X.Hyp p K) : 1 ≤ Real.log X.a := by
  have h := four_hundred_sixteen_le_a hX
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h2 := Real.exp_one_lt_d9
  linarith
end Formalism.MainNotions.SelectionLemmas.Pf.TE
