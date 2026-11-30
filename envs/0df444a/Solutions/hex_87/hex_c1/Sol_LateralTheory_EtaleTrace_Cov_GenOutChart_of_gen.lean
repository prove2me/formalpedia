-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOutChart_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:05:58.123134+00:00
-- url     : https://prove2.me/submissions/39de86e7-e177-4310-b730-935c46584f91

import Definitions.hex_ad.hex_8e.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfRing
import Definitions.hex_e8.hex_8c.Def_Development_EtaleCohomology_EtaleTrace_GenOutChartPfSect
import Theorems.hex_64.hex_8f.Thm_LateralTheory_EtaleTrace_Cov_SectOfLoc_pf
import Theorems.hex_25.hex_97.Thm_LateralTheory_EtaleTrace_Cov_GenOutChart_of_sect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h : ChartGen) : GenOutChart := GenOutChart_of_sect SectOfLoc_pf h
end LateralTheory.EtaleTrace.Cov
