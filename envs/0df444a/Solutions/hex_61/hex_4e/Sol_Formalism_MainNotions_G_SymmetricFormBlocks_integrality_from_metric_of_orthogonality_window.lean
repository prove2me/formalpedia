-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.integrality_from_metric_of_orthogonality_window
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:24:41.166298+00:00
-- url     : https://prove2.me/submissions/a786045b-d948-4e21-a0fc-bead784f01b4

import Definitions.hex_06.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestrictedBoundsWeakenFromNineToEight
import Definitions.hex_2c.hex_1e.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestBCdimOfYbc
import Definitions.hex_95.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_IntegralityFromMetricOfOrthogonalityWindow
import Theorems.hex_86.hex_7f.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_open_conditions_base_change
import Theorems.hex_cf.hex_02.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_theorem_A_closed_of_nine_open_bounds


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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hY : RestYbc) (h : OrthogonalityWindowLevelDimOnAdmissible D) : IntegralityFromMetricForLargeConstants D :=
  theorem_A_closed_of_nine_open_bounds D (open_conditions_base_change D hY h)
end Formalism.MainNotions.G.SymmetricFormBlocks
