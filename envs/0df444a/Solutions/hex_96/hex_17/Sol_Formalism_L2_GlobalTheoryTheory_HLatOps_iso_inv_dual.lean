-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.iso_inv_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:06.383385+00:00
-- url     : https://prove2.me/submissions/7c6a7520-eae2-4a3c-98c6-dd941f7ee683

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_1f.hex_e5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_numbers
import Theorems.hex_3d.hex_5f.Thm_Formalism_HN_DualPolygon_dualFrame_unit
import Theorems.hex_ff.hex_a3.Thm_Formalism_HN_dualPl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {A B : HLat K}
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution : IsoInvDual := by
  intro K _ _ _ _ A B I hG
  have hd := dualPl K A.V A.ι A.b A.X hG.1 A.L hG.2.1 hG.2.2
  have hX : FrameOK (HLatOps.dual A) := DualPolygon.dualFrame_unit A.X hG.1
  obtain ⟨h1, h2, h3, -⟩ := (I.dual hG.1).numbers hX hd.1
  exact ⟨h1, h2, h3⟩
end Formalism.L2.GlobalTheoryTheory.HLatOps
