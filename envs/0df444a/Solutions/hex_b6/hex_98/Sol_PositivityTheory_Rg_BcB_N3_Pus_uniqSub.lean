-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pus.uniqSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T09:42:54.934607+00:00
-- url     : https://prove2.me/submissions/1de0942e-cc2b-47f7-bc39-79baa94f8e54

import Definitions.hex_9d.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_IsSmoothCharUnr
import Definitions.hex_27.hex_3c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_UniqSub
import Theorems.hex_5d.hex_15.Thm_P2M_PositivityTheory_Rg_BcB_N3_Pus_uniqSub__d3f7a5c23927


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pus
namespace PositivityTheory.Rg.BcB.N3.Pus
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    UniqSub k := uniqSub'
end PositivityTheory.Rg.BcB.N3.Pus
