-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.wF_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:09:43.759085+00:00
-- url     : https://prove2.me/submissions/d903f936-7cdb-42d4-aa02-8fe2dbc3f9a2

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex
import Theorems.hex_83.hex_77.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_size_apW_m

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
theorem _root_.solution : X.wF.size = D.R.f * sA D.R.r ((Dm D + 2) * X.nW + 2 * D.R.r + (Dm D + 2) * X.Q0) ((Dm D + 2) * X.Q - 2) +
    (D.R.f : ℝ) * D.R.r * X.nP + 1 := size_apW_m _ _ _ _
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
