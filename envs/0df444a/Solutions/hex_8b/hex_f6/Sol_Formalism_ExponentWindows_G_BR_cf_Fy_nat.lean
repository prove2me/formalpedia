-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.cf_Fy_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:58:21.345046+00:00
-- url     : https://prove2.me/submissions/c519842c-3c10-4c87-9c5c-6f33c5077798

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_58.hex_33.Thm_Formalism_ExponentWindows_G_BR_cf_Fy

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
theorem _root_.solution (x : Fin r → PowerSeries Ks) (i : ℕ) :
    cf (Fy LL lam x) (i : ℤ) = ∑ k, PowerSeries.coeff i (x k) • ((1 : Ks) ⊗ₜ[LL] lam k) := by
  rw [cf_Fy]
  simp only [HahnSeries.ofPowerSeries_apply_coeff]
end Formalism.ExponentWindows.G.BR
