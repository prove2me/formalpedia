-- Prove2me | solution 1 for Formalism.MainNotions.N.Pv.LocalLengthBound.LB.evR_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:18.042351+00:00
-- url     : https://prove2.me/submissions/36b5908e-7138-4d57-8b14-e81c55faf2ea

import Mathlib
import Definitions.hex_6b.hex_77.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasics
import Definitions.hex_e9.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_EvROnePow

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.N.Ln03
variable {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  (p : ℕ) [Fact p.Prime] (m : ℕ) (hlm : ((p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
  {F : Type} [Field F] [Algebra O F]
namespace Formalism.MainNotions.N.Pv.LocalLengthBound.LB
theorem _root_.solution {x x' : F} (hx : Polynomial.aeval x (Zp (O := O) p m) = 0)
    (hx' : Polynomial.aeval x' (Zp (O := O) p m) = 0) (h : x = x') (f : PowerSeries O) :
    evR p m hlm hx f = evR p m hlm hx' f := by
  subst h
  rfl
end Formalism.MainNotions.N.Pv.LocalLengthBound.LB
