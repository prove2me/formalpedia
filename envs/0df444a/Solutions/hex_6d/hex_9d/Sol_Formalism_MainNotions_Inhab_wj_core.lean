-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.wj_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:27:10.040481+00:00
-- url     : https://prove2.me/submissions/6ba5991a-ebaa-4b1b-bce8-359acec023ae

import Definitions.hex_36.hex_ec.Def_Formalism_SharpRestriction_InertJacobiLevels_EtaSz
import Definitions.hex_4a.hex_7e.Def_Formalism_SharpRestriction_InertJacobiLevels_TwoPrimeFieldSatisfiesConditions
import Definitions.hex_63.hex_07.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmRec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (D : D7) (j : ℕ) (c : Bool) (t : G.HH D) : wj D j (tauOf D (c, t)) = (coreOf D).wjv j c t.val := by
  show wj D j (tauOf D (c, t)) =
    if h : j - 1 < D.R.m then
      (((D.hc (D.eTau.symm (plPsi D.R.toFrame c (D.R.ofNat t.val)))).e ⟨j - 1, h⟩ : ℚ) : ℝ) else 0
  rw [Formalism.HC.Frame.ofNat_val]
  rfl
end Formalism.MainNotions.Inhab
