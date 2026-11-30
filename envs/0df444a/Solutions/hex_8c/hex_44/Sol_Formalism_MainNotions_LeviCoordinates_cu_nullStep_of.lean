-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_nullStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:08:33.598136+00:00
-- url     : https://prove2.me/submissions/10754aa0-92f5-4e1e-a975-9c450c3e49ad

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_79.hex_28.Thm_Formalism_MainNotions_LeviCoordinates_cu_qmp
import Theorems.hex_7d.hex_7e.Thm_Formalism_MainNotions_LeviCoordinates_cu_rep_avoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
attribute [instance] cu_NObj.sN cu_NObj.sNf
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) (hmul : cu.MeasMul X) (hL : (cu_mu X).IsMulLeftInvariant) (hc : cu.CountGF X)
    (hfd : X.I.IsFundDom (cu_mu X) X.fund) : cu.NullStep X := by
  intro Z hZ ν hν
  exact Filter.Eventually.of_forall fun x => (cu_qmp X hmul hL ν x).ae (cu_rep_avoid X hL hc hfd Z hZ)
end Formalism.MainNotions.LeviCoordinates
