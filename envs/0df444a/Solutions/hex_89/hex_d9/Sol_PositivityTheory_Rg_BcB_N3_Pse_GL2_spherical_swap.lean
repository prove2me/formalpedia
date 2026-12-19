-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pse.GL2_spherical_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T08:37:52.168894+00:00
-- url     : https://prove2.me/submissions/d52fbba5-b278-4555-989f-4420590c7d9f

import Definitions.hex_a1.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseAsm
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Definitions.hex_93.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseStage
import Definitions.hex_b2.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseExp
import Definitions.hex_0d.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseBub
import Definitions.hex_5f.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2SphericalSwap
import Theorems.hex_5d.hex_89.Thm_PositivityTheory_Rg_BcB_N3_GL2LinkedPair_linked
import Theorems.hex_b1.hex_55.Thm_PositivityTheory_Rg_BcB_N3_Pse_unl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.N3 PositivityTheory.Rg.BcB.N3.Pse
open PositivityTheory.Rg.BcB.N3 GlobalTheory.SmGL
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.BcB.N3.Pse
theorem _root_.solution : GL2SphericalSwap k := fun a b hab => by
  by_cases hL : unrChar k a = unrChar k b * absPow k 1
  · exact PositivityTheory.Rg.BcB.N3.GL2LinkedPair.linked a b hL
  · exact unl a b hL hab
end PositivityTheory.Rg.BcB.N3.Pse
