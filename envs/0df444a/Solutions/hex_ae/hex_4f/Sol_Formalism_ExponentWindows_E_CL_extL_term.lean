-- Prove2me | solution 1 for Formalism.ExponentWindows.E.CL.extL_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:17:12.108806+00:00
-- url     : https://prove2.me/submissions/08e81123-c3e9-420d-aa8d-1d935e97ebc7

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Theorems.hex_b8.hex_8e.Thm_Formalism_ExponentWindows_E_CL_extL_cst
import Theorems.hex_61.hex_3d.Thm_Formalism_ExponentWindows_E_CL_cst_smul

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
theorem _root_.solution {r₁ r₂ : ℕ} (prL : (Fin r₁ → O) →ₗ[O] (Fin r₂ → O)) (a : PowerSeries O) (e : O)
    {v₁ : Fin r₁ → O} {v : Fin r₂ → O} (h : prL v₁ = e • v) :
    extL prL (a • cst v₁) = C e • (a • cst v) := by
  rw [map_smul, extL_cst, h, cst_smul, smul_comm]
end Formalism.ExponentWindows.E.CL
