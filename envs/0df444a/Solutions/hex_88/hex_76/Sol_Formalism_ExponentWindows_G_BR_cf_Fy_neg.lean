-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.cf_Fy_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:56:48.224058+00:00
-- url     : https://prove2.me/submissions/d6967ef4-b7fd-4470-b390-dc222f5d96dd

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_58.hex_33.Thm_Formalism_ExponentWindows_G_BR_cf_Fy
import Theorems.hex_ab.hex_b4.Thm_Formalism_ExponentWindows_G_BR_ofPS_coeff_neg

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
theorem _root_.solution (x : Fin r → PowerSeries Ks) {i : ℤ} (hi : i < 0) : cf (Fy LL lam x) i = 0 := by
  rw [cf_Fy]
  exact Finset.sum_eq_zero fun k _ => by rw [ofPS_coeff_neg _ hi, zero_smul]
end Formalism.ExponentWindows.G.BR
