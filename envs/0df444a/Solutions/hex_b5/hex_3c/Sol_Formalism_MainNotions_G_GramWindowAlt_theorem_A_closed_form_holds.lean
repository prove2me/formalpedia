-- Prove2me | solution 1 for Formalism.MainNotions.G.GramWindowAlt.theorem_A_closed_form_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:13.055638+00:00
-- url     : https://prove2.me/submissions/bac50869-6bb8-40da-9ada-6068e71cbc58

import Definitions.hex_e6.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_InitialPointNumericBound
import Definitions.hex_fa.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow_WinLvl
import Definitions.hex_4b.hex_ed.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LatMin
import Definitions.hex_7c.hex_0d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiagRank
import Definitions.hex_10.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_FockGramWindow
import Theorems.hex_f8.hex_be.Thm_Formalism_MainNotions_G_GramWindowAlt_restWinE_proved
import Theorems.hex_c2.hex_15.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_closed_of_minimal_vector
import Theorems.hex_6e.hex_04.Thm_PI_exists_minimalNormVector
import Theorems.hex_79.hex_d7.Thm_diagonal_rank_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GramWindowAlt
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction Formalism.MainNotions.G.SymmetricFormBlocks
namespace Formalism.MainNotions.G.GramWindowAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.flipOneThree.IntegralityFromMetricForLargeConstants D :=
  closed_of_minimal_vector D PI.exists_minimalNormVector diagonal_rank_bound (restWinE_proved D)
end Formalism.MainNotions.G.GramWindowAlt
