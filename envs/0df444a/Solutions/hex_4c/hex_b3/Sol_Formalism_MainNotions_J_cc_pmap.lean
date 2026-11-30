-- Prove2me | solution 1 for Formalism.MainNotions.J.cc_pmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:53:59.336242+00:00
-- url     : https://prove2.me/submissions/a93fce81-a3d2-486e-85ca-ea6f01524fe3

import Definitions.hex_dd.hex_53.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSo
import Definitions.hex_a2.hex_35.Def_Formalism_SharpRestriction_GrowthBounds_KerTies
import Definitions.hex_07.hex_5c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric
variable (p : ℕ) [Fact p.Prime]
namespace Formalism.MainNotions.J
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {a : PowerSeries A}
    (ha : PowerSeries.constantCoeff a = 0) : PowerSeries.constantCoeff (PowerSeries.map f a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, ha, map_zero]
end Formalism.MainNotions.J
