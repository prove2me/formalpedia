-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.Fy_mem_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:47:23.671092+00:00
-- url     : https://prove2.me/submissions/1a1a8619-ec0a-4fca-ae10-031c896b12aa

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_88.hex_76.Thm_Formalism_ExponentWindows_G_BR_cf_Fy_neg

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
open TensorProduct SlopeTestRemainingChoices PT
open Formalism.ExponentWindows.G.BR
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
variable {r : ℕ} (lam : Fin r → D)
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (x : Fin r → PowerSeries Ks) : Fy LL lam x ∈ Xi Ks (Tw (LL := LL) (D := D) 0) := by
  intro i
  simp only [Tw]
  split_ifs with h
  · rw [Submodule.baseChange_top]
    exact Submodule.mem_top
  · rw [cf_Fy_neg lam x (by omega)]
    exact Submodule.zero_mem _
end Formalism.ExponentWindows.G.BR
