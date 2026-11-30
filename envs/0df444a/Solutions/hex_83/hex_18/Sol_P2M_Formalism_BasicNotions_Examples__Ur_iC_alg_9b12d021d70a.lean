-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__Ur_iC_alg_9b12d021d70a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:26:40.711329+00:00
-- url     : https://prove2.me/submissions/ae2d3f82-5aa8-4257-bf8b-d2fc86efaf22

import Mathlib
import Definitions.hex_3f.hex_90.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.Ur
open Polynomial IsLocalRing
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
variable (M : Subfield C)
namespace Formalism.BasicNotions.Examples₂.Ur
theorem _root_.solution (a : ball M) : iC M (algebraMap _ _ a) = a := IsFractionRing.lift_algebraMap _ a
end Formalism.BasicNotions.Examples₂.Ur
