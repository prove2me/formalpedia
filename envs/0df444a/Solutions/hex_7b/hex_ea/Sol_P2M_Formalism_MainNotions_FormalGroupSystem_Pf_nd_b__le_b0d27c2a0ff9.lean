-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FormalGroupSystem_Pf_nd_b__le_b0d27c2a0ff9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:44.787087+00:00
-- url     : https://prove2.me/submissions/8f2a15b5-ffc3-4dbd-bbe5-22e33b070747

import Definitions.hex_68.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdLszLe
import Definitions.hex_1e.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NdBNonneg
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : L.sc.b' ≤ L.sc.a := by
  have hx : (1 : ℝ) < L.sc.x := L.sc.one_lt_alt
  have ha : 0 ≤ L.sc.a := by
    unfold Scale.a Scale.b
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  unfold Scale.b'
  apply div_le_self ha
  unfold Scale.X'
  exact Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
end Formalism.MainNotions.FormalGroupSystem.Pf
