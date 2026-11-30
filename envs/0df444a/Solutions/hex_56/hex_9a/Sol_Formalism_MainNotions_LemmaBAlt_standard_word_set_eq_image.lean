-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.standard_word_set_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:00:14.802555+00:00
-- url     : https://prove2.me/submissions/4b75917c-8dc2-4bfb-b6f4-2fac459a53c0

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (R : Type*) [CommRing R] (cond : PPath n N LL B → Prop) :
    {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ cond P ∧ G = Psi R P.mu I} =
      columnWord LL B R '' {x | cond x.1.1} := by
  ext G
  constructor
  · rintro ⟨P, I, hI, hc, rfl⟩; exact ⟨⟨(P, I), hI⟩, hc, rfl⟩
  · rintro ⟨⟨⟨P, I⟩, hI⟩, hc, rfl⟩; exact ⟨P, I, hI, hc, rfl⟩
end Formalism.MainNotions.LemmaBAlt
