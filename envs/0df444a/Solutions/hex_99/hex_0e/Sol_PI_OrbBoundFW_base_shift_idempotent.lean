-- Prove2me | solution 1 for PI.OrbBoundFW.base_shift_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:28:32.860644+00:00
-- url     : https://prove2.me/submissions/ff65a9f0-3732-4a87-8d4a-3da498b57c97

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
import Theorems.hex_f9.hex_e8.Thm_PI_OrbBoundFW_base_shift_add_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution (X : Inst D L) (h t : HH D) : X.bs h (X.bs h t) = X.bs h t := by
  obtain ⟨i, hi⟩ := X.bs_orb h t
  calc X.bs h (X.bs h t) = X.bs h (X.bs h t + i • h) := (base_shift_add_nsmul X h (X.bs h t) i).symm
    _ = X.bs h t := by rw [hi]
end PI.OrbBoundFW
