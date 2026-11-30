-- Prove2me | solution 1 for Formalism.L2.G.Pend.norm_wToC_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:27:57.954758+00:00
-- url     : https://prove2.me/submissions/ecd4d5b2-42fe-4197-8919-71bce15ad9a0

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
theorem _root_.solution (N : ℕ) (b : WW p) : ‖wToC p ((p : WW p) ^ N * b)‖ ≤ ((p : ℝ)⁻¹) ^ N := by
  rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_p_C]
  exact mul_le_of_le_one_right (pow_nonneg (r_nonneg p) N) (norm_wToC_le p b)
end Formalism.L2.G.Pend
