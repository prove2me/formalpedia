-- Prove2me | solution 1 for Formalism.MainNotions.S.LargeEv.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:59:27.840779+00:00
-- url     : https://prove2.me/submissions/ab938adf-7ae7-4895-9da4-7c4bd750b993

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.MainNotions
variable {eps : ℝ}
namespace Formalism.MainNotions.S
namespace LargeEv
theorem _root_.solution {Fm : FamP eps} {P Q : ℝ → ℝ → ∀ x, Fm.Ix x → Prop}
    (h : ∀ C' Cl x i, P C' Cl x i → Q C' Cl x i) (hP : LargeEv Fm P) : LargeEv Fm Q := by
  obtain ⟨a, b, c, hx⟩ := hP
  exact ⟨a, b, c, fun C' hC Cl hCl x hx' i => h _ _ _ _ (hx C' hC Cl hCl x hx' i)⟩
end LargeEv
end Formalism.MainNotions.S
