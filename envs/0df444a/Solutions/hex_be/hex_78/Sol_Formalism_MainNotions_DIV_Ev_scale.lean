-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Ev.scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:58:24.574144+00:00
-- url     : https://prove2.me/submissions/a58100ef-dc0a-401b-a540-fde888c5f05e

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}
namespace Formalism.MainNotions.DIV
namespace Ev
theorem _root_.solution (c : ℝ) : Ev Fm fun x _ i => c ≤ (Fm.L x i).sc.x := by
  unfold Ev
  exact ⟨c, fun x hx h1 i => by
    show c ≤ (Fm.L x i).sc.x
    rw [Fm.L_x x i h1]
    exact hx⟩
end Ev
end Formalism.MainNotions.DIV
