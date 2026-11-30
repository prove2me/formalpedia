-- Prove2me | solution 1 for Formalism.MainNotions.HeightShare.nrm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:27:47.087749+00:00
-- url     : https://prove2.me/submissions/3cd42f03-732d-439a-bf70-1d74c2c1cd26

import Mathlib
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_7e.hex_dc.Def_Formalism_SharpRestriction_Divisibility_HeightShare

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.HeightShare
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.BasicNotions
variable {F : Type} [Field F] [NumberField F] [StarRing F]
namespace Formalism.MainNotions.HeightShare
theorem _root_.solution (A : HLat F) (v : InfinitePlace F) (x : A.V) :
    nrm A v x = Real.sqrt (nsq A v (coordC A v x)) := rfl
end Formalism.MainNotions.HeightShare
