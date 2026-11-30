-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.extL_cst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T21:39:36.319735+00:00
-- url     : https://prove2.me/submissions/2f82f99f-86a5-4df0-acee-18ec0cbacfd0

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData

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
theorem _root_.solution {r₁ r₂ : ℕ} (f : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (v : Fin r₁ → O) :
    extL f (cst v) = cst (f v) := by
  ext1 i
  have h := RingHom.map_mulVec (C : O →+* PowerSeries O) (LinearMap.toMatrix' f) v i
  rw [LinearMap.toMatrix'_mulVec] at h
  simp only [extL, Matrix.toLin'_apply, cst]
  exact h.symm
end Formalism.ExponentWindows.E.CL
