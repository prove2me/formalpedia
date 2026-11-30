-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.standard_words_eq_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:55:58.262064+00:00
-- url     : https://prove2.me/submissions/eefdf0d7-3ed4-415d-8bd5-79028249b9ad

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
theorem _root_.solution (R : Type*) [CommRing R] :
    {G | ∃ P : PPath n N LL B, ∃ I : ℤ → Finset (Fin n), IsSt P.mu I ∧ G = Psi R P.mu I} =
      Set.range (columnWord LL B R) := by
  ext G
  constructor
  · rintro ⟨P, I, hI, rfl⟩; exact ⟨⟨(P, I), hI⟩, rfl⟩
  · rintro ⟨⟨⟨P, I⟩, hI⟩, rfl⟩; exact ⟨P, I, hI, rfl⟩
end Formalism.MainNotions.LemmaBAlt
