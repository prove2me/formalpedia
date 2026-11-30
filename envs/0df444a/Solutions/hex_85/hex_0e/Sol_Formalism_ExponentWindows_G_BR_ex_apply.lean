-- Prove2me | solution 1 for Formalism.ExponentWindows.G.BR.ex_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:40:04.303677+00:00
-- url     : https://prove2.me/submissions/5b723ada-343a-4c3f-b16b-446ac35038c8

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
variable {O : Type} [CommRing O] {r : ℕ}
namespace Formalism.ExponentWindows.G.BR
theorem _root_.solution (g : (Fin r → O) →ₗ[O] (Fin r → O)) (z : Fin r → PowerSeries O) (l : Fin r) :
    ex g z l = ∑ k, z k * PowerSeries.C (g (sv O k) l) := by
  unfold ex
  rw [Finset.sum_apply]
  rfl
end Formalism.ExponentWindows.G.BR
