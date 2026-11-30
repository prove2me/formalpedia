-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gramFac_X__bdc5cb3ab4dc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:43:31.432157+00:00
-- url     : https://prove2.me/submissions/85f79ec6-9dbc-4a8c-8ce2-31c9000ff144

import Definitions.hex_c1.hex_36.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoordH
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Theorems.hex_9f.hex_cf.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_gramFac_X
import Theorems.hex_9a.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_Cc_gramFac_of_isomEmb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.MainNotions.flipTwoThree Cc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
theorem _root_.solution (D : D7) : GramFac D.sp.X' :=
  gramFac_of_isomEmb _ _ D.sp.iX' D.sp.iX'_isom (gramFac_X D D.R.m le_rfl)
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
