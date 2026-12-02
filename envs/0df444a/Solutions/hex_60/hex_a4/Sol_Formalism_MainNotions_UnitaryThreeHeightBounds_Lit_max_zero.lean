-- Prove2me | solution 1 for Formalism.MainNotions.UnitaryThreeHeightBounds.Lit.max_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:13:07.298141+00:00
-- url     : https://prove2.me/submissions/23c044f1-9b26-4d23-b2f2-721ff396fa6e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_78.hex_72.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_InstLocalRingSymplecticCoefficients
import Definitions.hex_1e.hex_5c.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeIrreduciblePoints
import Definitions.hex_d1.hex_aa.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedCompletionLemmas
import Definitions.hex_4f.hex_05.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_GradedPowerSeriesLemmas
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Theorems.hex_18.hex_34.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_Gelander_max_zero
import Theorems.hex_52.hex_3d.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_LitE_max_zero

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
variable {V}
variable (D V)
namespace Formalism.MainNotions.UnitaryThreeHeightBounds
namespace Lit
theorem _root_.solution {D : D7} {V : VData D} {X : SymSp} {β cP cD : ℝ} (h : Lit D V X β cP cD) :
    Lit D V X (max β 0) cP cD := LitE.max_zero h
end Lit
end Formalism.MainNotions.UnitaryThreeHeightBounds
