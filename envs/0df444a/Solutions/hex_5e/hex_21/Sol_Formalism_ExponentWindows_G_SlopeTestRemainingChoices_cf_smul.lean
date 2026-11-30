-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.cf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:57:31.150185+00:00
-- url     : https://prove2.me/submissions/0374b953-6dfc-4ec8-bbe6-fe67b23e25fc

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.ExponentWindows.G.SlopeTestRemainingChoices
open TensorProduct
variable {LL Ks Δ D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.SlopeTestRemainingChoices
theorem _root_.solution (k : Ks) (f : Amb LL Ks D) (i : ℤ) : cf (k • f) i = k • cf f i := rfl
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
