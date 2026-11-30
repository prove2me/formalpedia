-- Prove2me | solution 1 for UpperTheory.V.Stk.cf_sumEl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:44:12.24043+00:00
-- url     : https://prove2.me/submissions/86a21b59-f8dd-432e-9925-757141d0f3aa

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow
import Theorems.hex_51.hex_27.Thm_UpperTheory_V_Stk_cf_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open UpperTheory UpperTheory.V UpperTheory.V.Stk
open UpperTheory.V.Bern
variable {G Γ : Type} [Group G] [Group Γ]
namespace UpperTheory.V.Stk
theorem _root_.solution (R : Type) [CommRing R] {M : ℕ} [NeZero M] (φ : (ZMod M)ˣ →* Γ) (f : ZMod M → ℤ) :
    cf R Γ (sumEl φ f) = sumEl φ fun b => (f b : R) := by
  simp only [sumEl, map_sum, cf_single]
end UpperTheory.V.Stk
