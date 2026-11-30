-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:16.777929+00:00
-- url     : https://prove2.me/submissions/fa353eef-be3e-4326-873b-eab55952b662

import Mathlib
import Definitions.hex_bd.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_XAddOneMonic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Pv Formalism.MainNotions.N.Pv.LocalLengthBound Formalism.MainNotions.N.Pv.LocalLengthBound.LB
open PowerSeries
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ)
variable (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
include hlm
variable {F : Type} [CommRing F] [Algebra O F]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
theorem _root_.solution {x : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0) (f : PowerSeries O) :
    evR p m hlm hx f = evP p m x f := rfl
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
