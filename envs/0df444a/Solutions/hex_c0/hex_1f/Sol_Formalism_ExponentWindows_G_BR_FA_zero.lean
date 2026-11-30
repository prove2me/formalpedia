-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.FA_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:44:23.85582+00:00
-- url     : https://prove2.me/submissions/5629125e-0082-422b-9a75-c52025ce11e3

import Mathlib
import Definitions.hex_68.hex_8b.Def_Formalism_DistinguishedUnitIdeals_BridgeLevelOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Definitions.hex_36.hex_7f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Bridge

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
theorem _root_.solution : FA LL lam ρ 0 = 0 := by
  simp [FA, Fy]
end Formalism.ExponentWindows.G.BR
