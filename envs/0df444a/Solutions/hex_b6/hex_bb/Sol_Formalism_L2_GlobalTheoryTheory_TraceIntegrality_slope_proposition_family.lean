-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.slope_proposition_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:35:52.818807+00:00
-- url     : https://prove2.me/submissions/2a4c0d42-90e6-4aba-893b-d56095c5eef8

import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Theorems.hex_9a.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_lower_slope_inequality_family
import Theorems.hex_94.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLower_of_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : ConclusionF5 Fm :=
  familySlopeLower_of_open Fm (lower_slope_inequality_family Fm)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
