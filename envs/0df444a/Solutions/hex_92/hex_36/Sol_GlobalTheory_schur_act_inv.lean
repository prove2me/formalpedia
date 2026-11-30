-- Prove2me | solution 1 for GlobalTheory.schur_act_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:29:06.378084+00:00
-- url     : https://prove2.me/submissions/174cd9f3-cfd3-4ea5-9d77-a22898302908

import Mathlib
import Definitions.hex_48.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurIsotypicSplittingInnerProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule
variable {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory
theorem _root_.solution (act : G →* Module.End ℂ H) (g : G) (y : H) : act g (act g⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
end GlobalTheory
