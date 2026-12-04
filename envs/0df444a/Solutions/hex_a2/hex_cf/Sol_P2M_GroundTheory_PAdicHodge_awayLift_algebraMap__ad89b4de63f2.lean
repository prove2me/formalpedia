-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_awayLift_algebraMap__ad89b4de63f2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:13:35.619247+00:00
-- url     : https://prove2.me/submissions/a79f14ab-1cb1-4bea-a9f8-ac42e8b59710

import Mathlib
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_a8.hex_16.Def_GroundTheory_PAdicHodge_BCrisRegular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {R F : Type*} [CommRing R] [CommRing F] {t : R} (f : R →+* F) (ht : IsUnit (f t))
namespace GroundTheory.PAdicHodge
theorem _root_.solution (x : R) :
    Localization.awayLift f t ht (algebraMap R (Localization.Away t) x) = f x :=
  IsLocalization.lift_eq _ x
end GroundTheory.PAdicHodge
