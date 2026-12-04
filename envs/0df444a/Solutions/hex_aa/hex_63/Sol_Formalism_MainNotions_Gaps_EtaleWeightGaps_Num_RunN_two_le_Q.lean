-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.two_le_Q
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T18:07:13.473152+00:00
-- url     : https://prove2.me/submissions/4c46b4e5-6dd2-4d06-ba50-432551ff26e4

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_f0.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_two_le_Tq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7}
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
variable (X : RunN D)
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
theorem _root_.solution : 2 ≤ X.Q := by
  unfold Q
  have := X.two_le_Tq
  omega
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
