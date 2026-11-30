-- Prove2me | solution 1 for LateralTheory.Fin.LeafChart.etale_chart_polynomial_algebra_property_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:55:33.622485+00:00
-- url     : https://prove2.me/submissions/17a32457-b0c9-42c2-8c93-67fb26eba622

import Definitions.hex_30.hex_ae.Def_Development_EtaleCohomology_CohomologicalPurity_LeafLocPf
import Definitions.hex_fe.hex_3b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafShrinkPf
import Definitions.hex_77.hex_91.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRankPf
import Definitions.hex_14.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPickPf
import Definitions.hex_c7.hex_81.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSpanPf
import Definitions.hex_62.hex_1c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafEtPf
import Definitions.hex_ca.hex_4d.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCoordPf
import Definitions.hex_f9.hex_77.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSecPf
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
import Definitions.hex_6e.hex_d4.Def_Development_EtaleCohomology_CohomologicalPurity_LeafNbhdPf
import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_af.hex_03.Def_Development_EtaleCohomology_CohomologicalPurity_FinLeafChart
import Theorems.hex_36.hex_c3.Thm_LateralTheory_CohomologicalPurity_LeafPolyPf_LeafPoly_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.LeafChart
namespace LateralTheory.Fin.LeafChart
theorem _root_.solution : LateralTheory.CohomologicalPurity.ChartCut.LeafPoly := by
  apply LateralTheory.CohomologicalPurity.LeafPolyPf.LeafPoly_of
end LateralTheory.Fin.LeafChart
