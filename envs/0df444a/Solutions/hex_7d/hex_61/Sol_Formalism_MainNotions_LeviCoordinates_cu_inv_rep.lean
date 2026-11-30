-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.cu_inv_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:05.586992+00:00
-- url     : https://prove2.me/submissions/6c6b2d5f-5e19-427f-8e45-7b17a9b8f005

import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_f0.hex_b0.Def_Formalism_FlagUnipotentLattices_CuspThresholdBound
import Definitions.hex_39.hex_5e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CuspidalRangeOfReproUnipotent
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep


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
theorem _root_.solution (X : CData) (τ : X.I.GA → ℝ) (hinv : ∀ γ ∈ X.I.GFset, ∀ y, τ (γ * y) = τ y) (z : X.I.GA) :
    τ (X.I.rep X.fund z) = τ z := by
  unfold AutInst.rep
  split_ifs with h
  · exact hinv _ h.choose_spec.1 z
  · rfl
end Formalism.MainNotions.LeviCoordinates
