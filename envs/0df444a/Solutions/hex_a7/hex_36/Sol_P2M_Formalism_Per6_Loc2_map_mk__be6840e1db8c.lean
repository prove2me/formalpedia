-- Prove2me | solution 1 for P2M_Formalism_Per6_Loc2_map_mk__be6840e1db8c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:15:40.379365+00:00
-- url     : https://prove2.me/submissions/7e816cae-19ba-46f3-846d-dbc08323a33b

import Mathlib
import Definitions.hex_0b.hex_05.Def_GroundTheory_PAdicHodge_ACrisBdRGalois
import Definitions.hex_e3.hex_18.Def_GroundTheory_PAdicHodge_BdRTGalois
import Definitions.hex_9c.hex_11.Def_GroundTheory_PAdicHodge_BdRField
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Theorems.hex_e5.hex_13.Thm_P2M_Formalism_Per6_Loc2_lift_mk__727f58f5637a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.Per6
open GroundTheory.PAdicHodge
variable {A : Type} [CommRing A] (a t : A)
variable {a t}
namespace Formalism.Per6
namespace Loc2
theorem _root_.solution (f : A →+* A) (ha : f a = a) (c : A) (hc : IsUnit (Loc2.mk₀ a t c))
    (ht : f t = c * t) (x : A) : Loc2.map f ha c hc ht (Loc2.mk₀ a t x) = Loc2.mk₀ a t (f x) :=
  Loc2.lift_mk₀ _ _ _ x
end Loc2
end Formalism.Per6
