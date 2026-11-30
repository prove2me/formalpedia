-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Loc.Ptf.traceForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:57:05.70124+00:00
-- url     : https://prove2.me/submissions/1a2ec5f4-18e7-4c80-b194-31b2773222a6

import Definitions.hex_7a.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceCompSmulRight
import Definitions.hex_4d.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceForm
import Definitions.hex_f2.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceFormCore
import Theorems.hex_ec.hex_98.Thm_PositivityTheory_RgUd_TP_Loc_Ptf_traceForm_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Loc PositivityTheory.RgUd.TP.Loc.Ptf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable {k : Type} [Field k] {n : ℕ}
namespace PositivityTheory.RgUd.TP.Loc.Ptf
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    TraceForm k := fun _ Z hZ => traceForm_core Z hZ
end PositivityTheory.RgUd.TP.Loc.Ptf
