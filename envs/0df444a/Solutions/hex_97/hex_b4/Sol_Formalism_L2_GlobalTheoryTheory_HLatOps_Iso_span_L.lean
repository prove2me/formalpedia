-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.Iso.span_L
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:31.544804+00:00
-- url     : https://prove2.me/submissions/892d0e0f-36f7-45c0-b6f1-2f20a9093273

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {A B : HLat K}
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
namespace Iso
theorem _root_.solution (I : Iso A B) : Submodule.span K (B.L : Set B.V) =
    (Submodule.span K (A.L : Set A.V)).map I.e.toLinearMap := by
  rw [← I.map_L, Submodule.map_coe, ← Submodule.span_image]
  rfl
end Iso
end Formalism.L2.GlobalTheoryTheory.HLatOps
