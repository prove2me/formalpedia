-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.lower_slope_inequality_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:25:09.489932+00:00
-- url     : https://prove2.me/submissions/b1a082c9-3358-4eb6-bdd1-3140d3601e01

import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Theorems.hex_9c.hex_60.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_column_exact_slope_family
import Theorems.hex_1c.hex_da.Thm_Formalism_MainNotions_flipTwoThree_familySlopeLowerOpen_of_std
import Theorems.hex_04.hex_ab.Thm_hook_length_bound
import Theorems.hex_fe.hex_51.Thm_standard_slope_lower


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : FamilySlopeLowerOpenPart Fm :=
  familySlopeLowerOpen_of_std standard_slope_lower hook_length_bound Fm (column_exact_slope_family Fm)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
