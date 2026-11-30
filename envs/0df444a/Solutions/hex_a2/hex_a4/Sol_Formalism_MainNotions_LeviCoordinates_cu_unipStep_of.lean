-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_unipStep_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:47:41.737503+00:00
-- url     : https://prove2.me/submissions/59452d10-fecc-4cf8-96e4-cde8a8d0bdd9

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_3d.hex_05.Thm_Formalism_MainNotions_LeviCoordinates_cu_NObj_phPZero_of
import Theorems.hex_2b.hex_11.Thm_Formalism_MainNotions_LeviCoordinates_cu_cstInv_of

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
theorem _root_.solution (X : CData) (hmul : cu.MeasMul X) (hL : (cu_mu X).IsMulLeftInvariant) (hU : cu.UnipFine X)
    (hI : cu.ExtInv X) : cu.UnipStep X := by
  intro W hW
  obtain ⟨O, hOn, hWeil, hNull, h0, v, hR, hZ⟩ := hU W hW
  refine ⟨O, hOn, hWeil, fun x => O.phPZero_of hNull h0 hR hZ x, fun T hT hP Fv hFv ν hν => ?_⟩
  obtain ⟨f', hinv, hff⟩ := hI T hT hP Fv hFv
  exact cu_cstInv_of X hmul hL hν O hOn hNull hinv hff
end Formalism.MainNotions.LeviCoordinates
