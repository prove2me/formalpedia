-- Prove2me | solution 1 for Formalism.L2.G.Pend.norm_wToC_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:29:05.664678+00:00
-- url     : https://prove2.me/submissions/758000f9-d99e-41ac-91fb-cdc5249b90ad

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_d4.hex_06.Thm_Formalism_L2_G_Pend_norm_wToC_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
namespace Formalism.L2.G.Pend
theorem _root_.solution (u : (WW p)ˣ) : ‖wToC p (u : WW p)‖ = 1 := by
  refine le_antisymm (norm_wToC_le p _) ?_
  have h1 : wToC p (u : WW p) * wToC p ((u⁻¹ : (WW p)ˣ) : WW p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  calc (1 : ℝ) = ‖wToC p (u : WW p)‖ * ‖wToC p ((u⁻¹ : (WW p)ˣ) : WW p)‖ := h2.symm
    _ ≤ ‖wToC p (u : WW p)‖ * 1 := mul_le_mul_of_nonneg_left (norm_wToC_le p _) (norm_nonneg _)
    _ = _ := mul_one _
end Formalism.L2.G.Pend
