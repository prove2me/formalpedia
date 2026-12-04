-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.theorem_A_closed_of_eight_open_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:54:12.051232+00:00
-- url     : https://prove2.me/submissions/52b241ed-4205-49fd-a5ae-93c9af0f4922

import Definitions.hex_a9.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromSevenToSix
import Definitions.hex_f5.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_MemLevelsIff
import Definitions.hex_a6.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromEightToSeven
import Theorems.hex_ea.hex_c4.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restricted_bounds_weaken_from_eight_to_seven
import Theorems.hex_ba.hex_aa.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_open_base_dims


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : RestOpen8E D) : IntegralityFromMetricForLargeConstants D :=
  closed_of_open_base_dims D (restricted_bounds_weaken_from_eight_to_seven D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
