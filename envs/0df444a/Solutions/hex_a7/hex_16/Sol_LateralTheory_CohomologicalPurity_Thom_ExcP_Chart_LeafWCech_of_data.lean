-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.ExcP.Chart.LeafWCech_of_data
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:15:09.976186+00:00
-- url     : https://prove2.me/submissions/8e5d4c0b-f3ea-4cbf-92a7-f799135d832e

import Definitions.hex_bc.hex_8f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechPf
import Definitions.hex_56.hex_53.Def_Development_EtaleCohomology_CohomologicalPurity_LeafWCechRec
import Theorems.hex_2f.hex_b5.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_leafCechRec
import Theorems.hex_33.hex_c5.Thm_LateralTheory_CohomologicalPurity_Thom_ExcP_Chart_LeafWCech_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcP LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
namespace LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
theorem _root_.solution (hD : LeafWData) : LeafWCech := LeafWCech_of leafCechRec hD
end LateralTheory.CohomologicalPurity.Thom.ExcP.Chart
