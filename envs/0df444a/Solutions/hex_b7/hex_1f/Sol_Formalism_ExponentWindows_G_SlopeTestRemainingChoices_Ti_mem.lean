-- Prove2me | solution 1 for Formalism.ExponentWindows.G.SlopeTestRemainingChoices.Ti_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T23:48:57.537554+00:00
-- url     : https://prove2.me/submissions/e2ad251b-ccc4-49fd-ab53-a9e388cc7b8f

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_b0.hex_99.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_mem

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
theorem _root_.solution (Lev : Level LL Ks Δ) (i : ℤ) (X : Submodule LL D) {v : Ks ⊗[LL] D}
    (hv : v ∈ X.baseChange Ks) : Ti Lev D i v ∈ X.baseChange Ks := by
  show ((Lev.u ^ i : LLˣ) : LL) • tD D Lev.σ v ∈ X.baseChange Ks
  exact Submodule.smul_of_tower_mem _ _ (tD_mem Lev.σ X hv)
end Formalism.ExponentWindows.G.SlopeTestRemainingChoices
