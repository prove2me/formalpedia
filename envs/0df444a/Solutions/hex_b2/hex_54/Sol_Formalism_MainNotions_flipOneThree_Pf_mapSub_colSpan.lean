-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.mapSub_colSpan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:12:26.072045+00:00
-- url     : https://prove2.me/submissions/cb14b0f5-7d4f-4717-b658-e20d592d82aa

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Theorems.hex_2d.hex_a7.Thm_Formalism_MainNotions_flipOneThree_Pf_mapSub_span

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
theorem _root_.solution (g : Matrix (Fin k) (Fin k) F₁) :
    mapSub J (colSpan R₁ g) = colSpan R₂ (g.map J.φF) := by
  unfold colSpan
  rw [mapSub_span, ← Set.range_comp]
  rfl
end Formalism.MainNotions.flipOneThree.Pf
