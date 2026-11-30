-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cuspidal_range_of_repro_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:53:00.661639+00:00
-- url     : https://prove2.me/submissions/42bdca42-400c-4320-81a2-43c2276e27e1

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_8c.hex_5a.Thm_Formalism_MainNotions_LeviCoordinates_cu_leftInv
import Theorems.hex_bd.hex_e1.Thm_Formalism_MainNotions_LeviCoordinates_cu_cst_zero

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
theorem _root_.solution (X : CData) (hf : X.μf.IsHaarMeasure) (hR : cu.ReproStep X) (hU : cu.UnipStep X) :
    X.CuspStep := by
  intro T hT hP Fv hFv W hW ν hν
  have := hν.1
  obtain ⟨O, -, hWeil, hZ, hI⟩ := hU W hW
  filter_upwards [hR T hT hP Fv hFv W hW ν hν] with x hx
  exact cu_cst_zero X (cu_leftInv X hf) ν (X.I.ext Fv) x hx.1 hx.2 O hWeil (hI T hT hP Fv hFv ν hν) (hZ x)
end Formalism.MainNotions.LeviCoordinates
