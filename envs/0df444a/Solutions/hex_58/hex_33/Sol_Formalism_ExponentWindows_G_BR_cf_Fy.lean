-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.cf_Fy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:46:54.930205+00:00
-- url     : https://prove2.me/submissions/710b82ee-0b9e-443e-8888-e1fc34baed8b

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_58.hex_78.Thm_Formalism_ExponentWindows_G_PT_cf_smul_cst
import Theorems.hex_9c.hex_8a.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sum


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
theorem _root_.solution (x : Fin r → PowerSeries Ks) (i : ℤ) :
    cf (Fy LL lam x) i =
      ∑ k, (HahnSeries.ofPowerSeries ℤ Ks (x k)).coeff i • ((1 : Ks) ⊗ₜ[LL] lam k) := by
  unfold Fy
  rw [cf_sum]
  simp only [cf_smul_cst]
end Formalism.ExponentWindows.G.BR
