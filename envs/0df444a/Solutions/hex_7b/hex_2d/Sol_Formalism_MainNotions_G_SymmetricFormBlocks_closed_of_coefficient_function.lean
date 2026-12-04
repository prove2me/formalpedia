-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.closed_of_coefficient_function
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:44:14.272607+00:00
-- url     : https://prove2.me/submissions/3e216df2-5e1f-4f70-821d-a7b22a730fd6

import Definitions.hex_8b.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_SymmetryFinitenessWindowLevelDimOnAdmissible
import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_47.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfCoefficientFunction
import Theorems.hex_e9.hex_85.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_symmetric_finite
import Theorems.hex_82.hex_23.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_restYbc_of_funY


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
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hF : RestFunY) (hO : OrthLat) (h : SymmetryFinitenessWindowLevelDimOnAdmissible D) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_symmetric_finite D (restYbc_of_funY hF) hO h
end Formalism.MainNotions.G.SymmetricFormBlocks
