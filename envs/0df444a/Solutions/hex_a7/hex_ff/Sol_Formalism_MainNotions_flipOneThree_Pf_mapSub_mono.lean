-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.mapSub_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:06.538142+00:00
-- url     : https://prove2.me/submissions/a2f256a3-80f6-4b35-a8b3-368b4272c1d6

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {R₁ F₁ R₂ F₂ : Type} [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂] [Algebra R₂ F₂]
variable (J : Iso2 R₁ F₁ R₂ F₂) {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {L L' : Submodule R₁ (Fin k → F₁)} (h : L ≤ L') : mapSub J L ≤ mapSub J L' :=
  fun _ hy => h hy
end Formalism.MainNotions.flipOneThree.Pf
