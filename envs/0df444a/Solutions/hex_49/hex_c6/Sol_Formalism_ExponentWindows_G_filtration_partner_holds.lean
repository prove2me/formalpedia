-- Prove2me | solution 1 for Formalism.ExponentWindows.G.filtration_partner_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:28.415274+00:00
-- url     : https://prove2.me/submissions/8b934272-9352-446a-9bff-1404a1fb1dc8

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : FlPOf := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R f' hFl hreg s hs w
  rw [hFl s hs]
  refine ⟨_, hreg s hs w, ?_⟩
  rw [smul_comm, R.pr_smul]
end Formalism.ExponentWindows.G
