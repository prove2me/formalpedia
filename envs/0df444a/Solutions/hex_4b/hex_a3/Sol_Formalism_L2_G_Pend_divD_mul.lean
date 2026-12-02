-- Prove2me | solution 1 for Formalism.L2.G.Pend.divD_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T09:44:22.13559+00:00
-- url     : https://prove2.me/submissions/cc78f62c-53a6-4b1d-8369-3ce0325ba432

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]
namespace Formalism.L2.G.Pend
theorem _root_.solution (j : ℕ) (h : Function.Injective (LinearMap.mulLeft X.G.Kf (denD X Kc j))) (P : DA X Kc j) :
    divD X Kc j (denD X Kc j * P) = P := by
  unfold divD
  rw [dif_pos h]
  exact LinearMap.congr_fun (Classical.choose_spec (LinearMap.exists_leftInverse_of_injective
    (LinearMap.mulLeft X.G.Kf (denD X Kc j)) (LinearMap.ker_eq_bot.2 h))) P
end Formalism.L2.G.Pend
