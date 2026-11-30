-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.FA_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:53:53.256709+00:00
-- url     : https://prove2.me/submissions/1ce0ecca-0d5d-4925-8285-93ad99c42143

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge
import Theorems.hex_95.hex_f2.Thm_Formalism_ExponentWindows_G_BR_Fy_add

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
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
  {LL : Type} [Field LL] [Algebra O LL] [IsFractionRing O LL] {Ks : Type} [CommRing Ks]
  [Algebra LL Ks] {D : Type} [AddCommGroup D] [Module LL D] {r : ℕ}
variable (lam : Fin r → D) (ρ : PowerSeries O →+* PowerSeries Ks)
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (y y' : Fin r → PowerSeries O) : FA LL lam ρ (y + y') = FA LL lam ρ y + FA LL lam ρ y' := by
  unfold FA
  rw [← Fy_add]
  congr 1
  funext k
  simp
end Formalism.ExponentWindows.G.BR
