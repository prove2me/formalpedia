-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN.wF_n
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:20:50.126787+00:00
-- url     : https://prove2.me/submissions/46b68f28-3c49-484f-9fad-697a8a5ccce0

import Definitions.hex_ab.hex_0b.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_SubsingletonQuotientOfIdealEqTop
import Definitions.hex_68.hex_48.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_BaseDegreeAtLiftIndex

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
theorem _root_.solution : X.wF.n = X.nP := rfl
end Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.RunN
