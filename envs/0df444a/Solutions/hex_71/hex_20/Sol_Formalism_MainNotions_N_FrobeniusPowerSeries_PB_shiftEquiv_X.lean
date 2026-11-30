-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:23:11.401467+00:00
-- url     : https://prove2.me/submissions/cefd6b67-75cb-4f30-a76f-4f4d0703dd9d

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
theorem _root_.solution : shiftEquiv t ht X = X + C t := by
  first
  | exact shift_X t ht
  | (show shift t ht X = X + C t; exact shift_X t ht)
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
