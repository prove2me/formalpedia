-- Prove2me | solution 1 for UpperTheory.V.Stk.cf_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:29:14.814921+00:00
-- url     : https://prove2.me/submissions/525ccf93-6c04-40ee-be54-98ad08caf041

import Definitions.hex_15.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_BernoulliNumbers_MapGenBChar
import Definitions.hex_56.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerElements_SamePrimesMulPow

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
theorem _root_.solution (R : Type) [CommRing R] (g : Γ) (n : ℤ) :
    cf R Γ (MonoidAlgebra.single g n) = MonoidAlgebra.single g (n : R) := by
  simp [cf]
end UpperTheory.V.Stk
