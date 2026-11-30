-- Prove2me | solution 1 for Formalism.IndefR.Lift.IsAdjOf.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:42:35.207607+00:00
-- url     : https://prove2.me/submissions/08f86eeb-759a-4a63-8942-2ed67e6f3cec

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
namespace IsAdjOf
theorem _root_.solution {ipM : M →ₗ[ℂ] M →ₗ⋆[ℂ] ℂ} {ipN : N →ₗ[ℂ] N →ₗ⋆[ℂ] ℂ} {A : M →ₗ[ℂ] N}
    {B B' : N →ₗ[ℂ] M} (hnd : ∀ z, (∀ x, ipM x z = 0) → z = 0)
    (h : IsAdjOf ipM ipN A B) (h' : IsAdjOf ipM ipN A B') : B = B' := by
  apply LinearMap.ext
  intro y
  have h0 : B y - B' y = 0 := hnd _ (fun x => by rw [map_sub, ← h x y, ← h' x y, sub_self])
  exact sub_eq_zero.mp h0
end IsAdjOf
end Formalism.IndefR.Lift
