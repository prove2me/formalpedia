-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.LocGlob3G.toN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:55:01.229252+00:00
-- url     : https://prove2.me/submissions/caad109f-8e70-4b4e-b53f-cb1f4cfd85ce

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV
open Formalism Formalism.MainNotions Formalism.MainNotions.UnitaryThreeHeightBounds
variable (D : D7) (V : VData D)
variable {D}
variable (D)
open NumberField IsDedekindDomain
variable {D}
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
namespace LocGlob3G
theorem _root_.solution {D : D7} {V : VData D} (h : LocGlob3G V) : LocGlob3N V :=
  fun l _ _ K _ h2 hc π hπ ι ρ hρ _ _ _ _ M hM _ j _ hri hr => h l ι K h2 hc π hπ ρ hρ j hri M hM hr.1 hr.2
end LocGlob3G
end Formalism.MainNotions.UnitaryThreeHeightBounds
