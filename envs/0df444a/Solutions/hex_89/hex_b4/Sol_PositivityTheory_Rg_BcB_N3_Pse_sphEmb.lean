-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.N3.Pse.sphEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T08:40:01.634179+00:00
-- url     : https://prove2.me/submissions/d778cd91-54a7-4efe-adf3-fbcf07f5b140

import Definitions.hex_a1.hex_d5.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseAsm
import Definitions.hex_7e.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2LinkedPair
import Definitions.hex_6a.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_NoLinkRev
import Definitions.hex_93.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseStage
import Definitions.hex_b2.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseExp
import Definitions.hex_0d.hex_b1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_PseBub
import Definitions.hex_5f.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SphericalEmbeddings_GL2SphericalSwap
import Theorems.hex_89.hex_d9.Thm_PositivityTheory_Rg_BcB_N3_Pse_GL2_spherical_swap
import Theorems.hex_96.hex_1d.Thm_PositivityTheory_Rg_BcB_N3_PseBub_bubble
import Theorems.hex_3b.hex_d4.Thm_PositivityTheory_Rg_BcB_N3_PseExp_expSph
import Theorems.hex_82.hex_88.Thm_PositivityTheory_Rg_BcB_N3_PseSat_satPerm
import Theorems.hex_c7.hex_8f.Thm_PositivityTheory_Rg_BcB_N3_PseStage_stageLift
import Theorems.hex_97.hex_21.Thm_PositivityTheory_Rg_BcB_N3_Pse_sphEmb_of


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
theorem _root_.solution : SphEmb k :=
  sphEmb_of k (GL2_spherical_swap k) (PositivityTheory.Rg.BcB.N3.PseStage.stageLift k) PositivityTheory.Rg.BcB.N3.PseExp.expSph
    PositivityTheory.Rg.BcB.N3.PseSat.satPerm PositivityTheory.Rg.BcB.N3.PseBub.bubble
end PositivityTheory.Rg.BcB.N3.Pse
