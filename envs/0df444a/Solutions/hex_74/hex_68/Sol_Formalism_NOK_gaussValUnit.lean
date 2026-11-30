-- Prove2me | solution 1 for Formalism.NOK.gaussValUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:39:55.482306+00:00
-- url     : https://prove2.me/submissions/f706cded-49d4-4d11-8b9f-8cd4bc56e2db

import Definitions.hex_2e.hex_6e.Def_Formalism_GaussValuationBounds_GaussUnit
import Definitions.hex_13.hex_18.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussBasic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
open scoped ENNReal
open IsDiscreteValuationRing
namespace Formalism.NOK
theorem _root_.solution : GaussUnit := by
  intro O _ _ _ x _ u hu
  obtain ⟨w, hw⟩ := hu.map (PowerSeries.constantCoeff (R := O))
  refine le_antisymm ((iInf_le _ 0).trans ?_) (by simp)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hw, addVal_eq_zero_of_unit]
  simp
end Formalism.NOK
