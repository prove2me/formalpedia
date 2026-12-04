-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.NormalVectorPairings.NmlSep_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:39:16.745621+00:00
-- url     : https://prove2.me/submissions/89adb996-b5a3-40d7-91d8-60d27f049931

import Mathlib
import Definitions.hex_37.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MemXflagMapLF
import Definitions.hex_c5.hex_b9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NmlPtDCHolds
import Theorems.hex_db.hex_11.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_NmlPtDC_holds
import Theorems.hex_19.hex_c3.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_nmlSep_of
import Theorems.hex_d2.hex_c9.Thm_Formalism_L2_SG_NGCut_NormalVectorPairings_normalsLemmaG3_holds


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
open Module Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.FourierDecayAlt
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut Formalism.L2.SG.TermOp
set_option maxHeartbeats 1600000
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut Formalism.L2.SG.NGCut.NormalVectorPairings
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : HidaSetting D} (Y : Full X) {u u' : D.what₂.Word}
namespace Formalism.L2.SG.NGCut.NormalVectorPairings
theorem _root_.solution : NmlSep := nmlSep_of NmlPtDC_holds normalsLemmaG3_holds
end Formalism.L2.SG.NGCut.NormalVectorPairings
