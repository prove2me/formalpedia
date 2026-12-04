-- Prove2me | solution 2 for PositivityTheory.Rg.Sw.AbsSt.vacuum_generates_polynomials
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:41:49.599042+00:00
-- url     : https://prove2.me/submissions/17d279a9-5714-4237-ae5c-b0d0fc2f0ed9

import Definitions.hex_2f.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GenCoreTop
import Definitions.hex_57.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TwoSided
import Definitions.hex_63.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GaussianPlaneIntegrals_NullIff
import Definitions.hex_39.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_PolynomialDerivatives_LcOf
import Definitions.hex_37.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacuumGeneratesPolynomials
import Theorems.hex_9c.hex_91.Thm_PositivityTheory_Rg_Sw_AbsSt_genCore_top
import Theorems.hex_c3.hex_c5.Thm_PositivityTheory_Rg_Sw_cyc_of
import Theorems.hex_27.hex_a6.Thm_PositivityTheory_Rg_Sw_fft
import Theorems.hex_17.hex_65.Thm_PositivityTheory_Rg_Sw_lc_of
import Theorems.hex_42.hex_4c.Thm_PositivityTheory_Rg_Sw_nullIff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution : GenCore := genCore_top (cyc_of fft) (lc_of fft) nullIff
end PositivityTheory.Rg.Sw.AbsSt
