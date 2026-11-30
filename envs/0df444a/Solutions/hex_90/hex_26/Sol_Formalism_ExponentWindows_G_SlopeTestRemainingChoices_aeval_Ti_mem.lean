-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.aeval_Ti_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:04:48.354933+00:00
-- url     : https://prove2.me/submissions/cae7c444-2542-4498-88c6-4cc7ee0e3e3a

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_62.hex_62.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_aeval_mem
import Theorems.hex_b7.hex_1f.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_Ti_mem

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
theorem _root_.solution (Lev : Level LL Ks Δ) (i : ℤ) (X : Submodule LL D) (P : Polynomial LL)
    {v : Ks ⊗[LL] D} (hv : v ∈ X.baseChange Ks) :
    Polynomial.aeval (Ti Lev D i) P v ∈ X.baseChange Ks := aeval_mem (Ti Lev D i) ((X.baseChange Ks).restrictScalars LL)
    (fun _ hw => Ti_mem Lev i X hw) P hv
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
