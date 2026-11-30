-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.lifts_mod_const_of_no_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:42:33.927515+00:00
-- url     : https://prove2.me/submissions/a745f0a3-37df-44bf-b1d4-8d1685e25ad0

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_fc.hex_93.Thm_Formalism_ExponentWindows_E_CL_II_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
namespace Formalism.ExponentWindows.E.CL
theorem _root_.solution : ConstLiftNone := by
  intro hM O _ _ _ ϖ hϖ ℓ ell r₁ r₂ a₀ p H b kind U₁ U₂ prL hS hk y hy
  obtain ⟨h2, hP, -, hs₂, hup⟩ := hS
  refine ⟨0, y, II_zero _ _ _ _ _ _ _, (hM O ϖ hϖ ℓ ell r₂ p H b kind U₂ h2 hP hs₂ hup hk y).1 hy, ?_⟩
  simp
end Formalism.ExponentWindows.E.CL
