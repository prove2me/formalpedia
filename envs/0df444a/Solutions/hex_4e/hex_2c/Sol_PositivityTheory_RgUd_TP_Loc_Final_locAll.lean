-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Final.locAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:41:21.030864+00:00
-- url     : https://prove2.me/submissions/437bd739-7d86-42e8-804d-7451548693d0

import Definitions.hex_f2.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceFormCore
import Definitions.hex_91.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_SymmetricIndices_IndexSym
import Definitions.hex_18.hex_4f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Psplit
import Definitions.hex_fb.hex_d1.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_Ptransl
import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceForm
import Theorems.hex_4f.hex_de.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_locAll_of
import Theorems.hex_71.hex_26.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_locChi
import Theorems.hex_14.hex_70.Thm_PositivityTheory_RgUd_TP_Loc_Psplit_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Loc.Final
theorem _root_.solution : LocAll k := PositivityTheory.RgUd.TP.Loc.Psplit.locAll_of k (PositivityTheory.RgUd.TP.Loc.Psplit.split k) (PositivityTheory.RgUd.TP.Loc.Psplit.locChi k)
end PositivityTheory.RgUd.TP.Loc.Final
