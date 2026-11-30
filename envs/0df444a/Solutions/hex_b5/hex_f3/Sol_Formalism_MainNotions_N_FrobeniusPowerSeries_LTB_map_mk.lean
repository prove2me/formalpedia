-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.LTB.map_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:40:39.964438+00:00
-- url     : https://prove2.me/submissions/8f4d8f79-8257-4f7d-a52f-a7fe7c5beb82

import Mathlib
import Definitions.hex_e6.hex_1d.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGLLatBasisOfIsSplitEquiv
import Definitions.hex_99.hex_d4.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ThetaAtRootAlt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
theorem _root_.solution {x₀ : O} (hx : x₀ ∈ IsLocalRing.maximalIdeal O) :
    PowerSeries.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O)) (X - C x₀) = X := by
  have h : Ideal.Quotient.mk (IsLocalRing.maximalIdeal O) x₀ = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 hx
  rw [map_sub, PowerSeries.map_X, PowerSeries.map_C, h, map_zero, sub_zero]
end Formalism.MainNotions.N.FrobeniusPowerSeries.LTB
