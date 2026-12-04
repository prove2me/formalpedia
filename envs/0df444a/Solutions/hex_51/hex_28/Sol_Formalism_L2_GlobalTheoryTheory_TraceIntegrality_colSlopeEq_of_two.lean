-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colSlopeEq_of_two
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:43:18.217936+00:00
-- url     : https://prove2.me/submissions/2e0edabe-a683-4e91-8021-17f34302c5e3

import Mathlib
import Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions.flipTwoThree
theorem solution (h2 : ZBasisStd) (D : D7) (h3 : QSlope D) : ColSlopeEq D := by
  exact Formalism.L2.GlobalTheoryTheory.TraceIntegrality.column_lattice_exact_slope (D)
