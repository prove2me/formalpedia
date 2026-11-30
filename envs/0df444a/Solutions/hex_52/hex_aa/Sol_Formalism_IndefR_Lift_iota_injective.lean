-- Prove2me | solution 1 for Formalism.IndefR.Lift.iota_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:33:52.201693+00:00
-- url     : https://prove2.me/submissions/42d4d621-a6eb-44c4-b8e1-0c3bb6fa1685

import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.IndefR Formalism.IndefR.Lift
variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
namespace Formalism.IndefR.Lift
theorem _root_.solution (dn : M →ₗ[ℂ] N) (V0 : Submodule ℂ M) : Function.Injective (iota dn V0) := by
  rw [← LinearMap.ker_eq_bot]
  first
    | exact Submodule.ker_liftQ_eq_bot _ _ _ le_rfl
    | exact Submodule.ker_liftQ_eq_bot _ _ le_rfl
    | exact Submodule.ker_liftQ_eq_bot' _ _ rfl
end Formalism.IndefR.Lift
