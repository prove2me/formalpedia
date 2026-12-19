-- Prove2me | solution 1 for GlobalTheory.RgGu.genericUnlinkedGL_of_segRep2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:45:23.082378+00:00
-- url     : https://prove2.me/submissions/29955486-9d5f-40c8-b795-6d8ac95745b1

import Mathlib
import Definitions.hex_c6.hex_e5.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_GenericUnlinkedGLOf
import Definitions.hex_84.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_TopAll
import Definitions.hex_ab.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_Realize
import Definitions.hex_8c.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_NuPairInjectivity_NuPair
import Definitions.hex_85.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentJacquetAll
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_82.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_GenericUnlinkedGLOfSegRep2
import Theorems.hex_17.hex_e6.Thm_GlobalTheory_CompanionTheory_BZNuPairAsm_nuPair
import Theorems.hex_c1.hex_02.Thm_GlobalTheory_CompanionTheory_SegCoarse_lSegJacquet
import Theorems.hex_db.hex_6a.Thm_GlobalTheory_RgGu_Nup2_nuPair
import Theorems.hex_46.hex_95.Thm_GlobalTheory_RgGu_genericUnique
import Theorems.hex_7a.hex_4f.Thm_GlobalTheory_RgGu_genericUnlinkedGL_of
import Theorems.hex_bb.hex_ee.Thm_GlobalTheory_RgGu_suppExists
import Theorems.hex_9a.hex_c2.Thm_GlobalTheory_RgGu_unlinkedRealize
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RgGu
namespace GlobalTheory.RgGu
theorem _root_.solution (hZ : GlobalTheory.Published.SegmentRepresentation) : GlobalTheory.Published.GenericUnlinkedGL :=
  genericUnlinkedGL_of (fun k _ _ _ _ _ => suppExists k) (fun k _ _ _ _ _ => genericUnique k)
    (fun k _ _ _ _ _ => unlinkedRealize (k := k)
      (GlobalTheory.CompanionTheory.SegCoarse.lSegJacquet PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top hZ) (GlobalTheory.RgGu.Nup2.nuPair k))
end GlobalTheory.RgGu
