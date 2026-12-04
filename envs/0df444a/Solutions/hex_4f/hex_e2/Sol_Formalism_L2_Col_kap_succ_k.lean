-- Prove2me | solution 1 for Formalism.L2.Col.kap_succ_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:09:03.202195+00:00
-- url     : https://prove2.me/submissions/07d2e46d-3572-46f1-9505-1a2fd96b0749

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Theorems.hex_ef.hex_df.Thm_Formalism_L2_Col_brz_N_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality
namespace Formalism.L2.Col
theorem _root_.solution (R : Ranks) : kap R + 1 = R.k := (kap_succ R).trans (brz_N_zero R)
end Formalism.L2.Col
