-- Prove2me | solution 1 for PositivityTheory.Gud.generic_unitary_dual_GL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T09:55:33.992363+00:00
-- url     : https://prove2.me/submissions/fb8644ff-9efd-44da-b43e-6eeecc634570

import Definitions.hex_2a.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_GenericUnitaryDualGLHolds
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_a9.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnitaryDualGlStatement
import Definitions.hex_ae.hex_e5.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_GenericUnitaryDual_GenericUnitaryDualGL
import Theorems.hex_1e.hex_71.Thm_PositivityTheory_Gud_Fin_genericUnitaryDualGL_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Gud
namespace PositivityTheory.Gud
theorem _root_.solution : True → GlobalTheory.Published.SquareIntegrableSegment → GlobalTheory.Published.GenericUnlinkedGL → GlobalTheory.Published.LanglandsMultisegments →
    GlobalTheory.Published.StandardCosocleGL → GlobalTheory.Published.GenericUnitaryDualGL := fun _ _ _ _ _ => Fin.genericUnitaryDualGL_holds
end PositivityTheory.Gud
