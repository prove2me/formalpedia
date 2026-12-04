-- Prove2me | solution 1 for Formalism.L2.G.Pend.denD_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:39:01.688801+00:00
-- url     : https://prove2.me/submissions/08881eea-73f6-4acc-967e-4038e62be248

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Theorems.hex_d8.hex_29.Thm_Formalism_L2_G_Pend_det_yMat_ne_zero
import Theorems.hex_c2.hex_66.Thm_Formalism_L2_G_Pend_det_YtMat_ne_zero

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
theorem _root_.solution (j : ℕ) : denD X Kc j ≠ 0 := by
  unfold denD
  refine Finset.prod_ne_zero_iff.2 fun v _ => Finset.prod_ne_zero_iff.2 fun s _ => ?_
  split_ifs
  · exact mul_ne_zero (pow_ne_zero _ (det_yMat_ne_zero X Kc j v s)) (pow_ne_zero _ (det_YtMat_ne_zero X Kc j v s))
  · exact one_ne_zero
end Formalism.L2.G.Pend
