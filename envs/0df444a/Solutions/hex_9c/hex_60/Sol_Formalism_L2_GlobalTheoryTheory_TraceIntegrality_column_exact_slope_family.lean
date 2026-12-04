-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.column_exact_slope_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:12:58.73627+00:00
-- url     : https://prove2.me/submissions/5ab2f709-704e-4f71-883d-9ee437d3f450

import Definitions.hex_2d.hex_11.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ColumnLatticeExactSlope
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Theorems.hex_25.hex_8d.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_column_lattice_exact_slope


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : fam0 Fm ColSlopeEq :=
  ⟨0, fun _ _ _ _ => column_lattice_exact_slope _⟩
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
