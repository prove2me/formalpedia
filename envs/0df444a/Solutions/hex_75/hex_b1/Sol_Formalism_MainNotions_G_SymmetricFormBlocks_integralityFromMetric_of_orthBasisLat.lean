-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.integralityFromMetric_of_orthBasisLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:42.0864+00:00
-- url     : https://prove2.me/submissions/60bbe950-d758-4c98-b02b-0c2777c3dfef

import Definitions.hex_a2.hex_b4.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_ClosedOfOrthogonalBasis
import Definitions.hex_19.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CommCondition
import Definitions.hex_74.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthBasisLat
import Theorems.hex_ae.hex_d4.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_symmetric_dims_of_windows
import Theorems.hex_91.hex_f5.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_orthogonal_basis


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hB : OrthBasisLat) (hG : GoodLeSmall) (h : RestWinE D) :
    IntegralityFromMetricForLargeConstants D :=
  closed_of_orthogonal_basis D hB hG (symmetric_dims_of_windows D h)
end Formalism.MainNotions.G.SymmetricFormBlocks
