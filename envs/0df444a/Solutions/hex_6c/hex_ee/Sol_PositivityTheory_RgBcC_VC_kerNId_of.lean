-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.kerNId_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:22:47.057145+00:00
-- url     : https://prove2.me/submissions/95249b93-67ca-4bb4-a050-d6bf9bce7a9d

import Definitions.hex_7a.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNIdC
import Definitions.hex_ce.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerNId
import Theorems.hex_3b.hex_c7.Thm_P2M_PositivityTheory_RgBcC_VC_kerNId_of__15365d148d26

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC KN
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgBcC.VC
theorem _root_.solution (hLg : LgCpt) (_ : IntSmooth) : KerNId := kerNId_of' hLg
end PositivityTheory.RgBcC.VC
