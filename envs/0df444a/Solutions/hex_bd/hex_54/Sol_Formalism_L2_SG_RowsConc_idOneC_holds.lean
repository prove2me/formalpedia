-- Prove2me | solution 1 for Formalism.L2.SG.RowsConc.idOneC_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:52:41.073582+00:00
-- url     : https://prove2.me/submissions/8a496a18-54cc-4521-8aff-7900a39e1258

import Mathlib
import Definitions.hex_8e.hex_9f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCL
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_14.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DiagCLC
import Theorems.hex_02.hex_b0.Thm_Formalism_L2_SG_Closed_FoldOKC_outright
import Theorems.hex_28.hex_9f.Thm_Formalism_L2_SG_Closed_FundExistsC_holds
import Theorems.hex_31.hex_ef.Thm_Formalism_L2_SG_Closed_IdCellDiagC_holds
import Theorems.hex_b1.hex_fb.Thm_Formalism_L2_SG_Closed_OOIntAllC_outright
import Theorems.hex_44.hex_61.Thm_Formalism_L2_SG_RowsConc_idOneC_of_full


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RowsConc
namespace Formalism.L2.SG.RowsConc
theorem _root_.solution : IdOneC :=
  idOneC_of_full Formalism.L2.SG.Closed.FoldOKC_outright Formalism.L2.SG.Closed.FundExistsC_holds
    Formalism.L2.SG.Closed.OOIntAllC_outright Formalism.L2.SG.Closed.IdCellDiagC_holds
end Formalism.L2.SG.RowsConc
