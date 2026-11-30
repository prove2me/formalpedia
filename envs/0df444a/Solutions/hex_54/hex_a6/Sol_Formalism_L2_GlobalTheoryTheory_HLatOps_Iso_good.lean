-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.Iso.good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T04:41:46.716207+00:00
-- url     : https://prove2.me/submissions/f7a5725c-e44b-4dcb-a2b5-ab1cf6125526

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_97.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_span_L
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg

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
theorem _root_.solution (I : Iso A B) (h : A.Good) : B.Good := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨I.frameOK h1, I.fg h2, ?_⟩
  rw [I.span_L, h3, Submodule.map_top]
  exact I.e.range
end Iso
end Formalism.L2.GlobalTheoryTheory.HLatOps
