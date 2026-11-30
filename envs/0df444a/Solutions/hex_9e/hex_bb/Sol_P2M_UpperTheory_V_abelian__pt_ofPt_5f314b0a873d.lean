-- Prove2me | solution 1 for P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:08:22.584056+00:00
-- url     : https://prove2.me/submissions/59cb912b-21a0-4255-97e3-99f343e65a2a

import Mathlib
import Definitions.hex_3f.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_LocalRingsCompletion_IsCharOneOfSubsingleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.abelian₂
variable {O : Type*} [CommRing O] [IsLocalRing O]
namespace UpperTheory.V.abelian₂
theorem _root_.solution (a : maximalIdeal O) : pt (ofPt a) = a := Subtype.ext (by simp [ofPt])
end UpperTheory.V.abelian₂
