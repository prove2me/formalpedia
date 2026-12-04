-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.colSlopeEq_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:55:12.93407+00:00
-- url     : https://prove2.me/submissions/f3f9f7b9-3de5-475d-bfdc-fe62d88341cc

import Mathlib
import Definitions.hex_a7.hex_d1.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColSlopeEq
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_51.hex_38.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PColStd
import Theorems.hex_54.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_translate_span_eq
import Theorems.hex_7c.hex_01.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_colSlopeEq_of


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
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (h2 : ZBasisStd) (D : D7) (h3 : QSlope D) : ColSlopeEq D := colSlopeEq_of translate_span_eq h2 D h3
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
