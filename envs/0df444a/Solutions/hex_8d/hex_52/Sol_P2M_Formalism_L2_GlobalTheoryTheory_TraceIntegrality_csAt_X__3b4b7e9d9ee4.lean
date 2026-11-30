-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_X__3b4b7e9d9ee4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:44:22.789347+00:00
-- url     : https://prove2.me/submissions/f4b22919-57ea-489b-98ba-6af6f80348dd

import Definitions.hex_32.hex_b7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PMsShort
import Definitions.hex_32.hex_2c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_CTEqConjTranspose
import Theorems.hex_10.hex_74.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_of_isomEmb
import Theorems.hex_d2.hex_6c.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_csAt_X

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
open Matrix
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : CSAt D.sp.X' :=
  csAt_of_isomEmb D.sp.X' (D.sp.X D.R.m) D.sp.iX' D.sp.iX'_isom (csAt_X D D.R.m le_rfl)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
