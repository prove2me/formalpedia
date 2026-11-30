-- Prove2me | solution 1 for ConditionalKappaBounds.G2.geometric_generic_of_layer_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:43.212101+00:00
-- url     : https://prove2.me/submissions/9870c0ba-fad3-4216-83b5-19a05fac2f3e

import Mathlib
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_0c.hex_bd.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_UCardChoose
import Definitions.hex_3e.hex_1e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GeoProdPow
import Definitions.hex_54.hex_ea.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_GeometricGenericity
import Theorems.hex_62.hex_2f.Thm_ConditionalKappaBounds_G2_geometric_generic_of_hypothesis
import Theorems.hex_30.hex_b5.Thm_ConditionalKappaBounds_G2_uCard_of_tied

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ConditionalKappaBounds ConditionalKappaBounds.G2
open Formalism.BasicNotions Formalism.MainNotions
namespace ConditionalKappaBounds.G2
theorem _root_.solution (hc : GaussianProductPowerBound) (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (T : Formalism.L2.NExpTied D) :
    ThetaNormsAndLinks.admG2 D :=
  geometric_generic_of_hypothesis hc D L P (uCard_of_tied D T)
end ConditionalKappaBounds.G2
