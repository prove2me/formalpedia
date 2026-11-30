-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.TubeCut.EtaleAugInj_of_augInjAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:16.387141+00:00
-- url     : https://prove2.me/submissions/ad1fac3f-735b-4db9-b56a-f17241b8ac13

import Definitions.hex_83.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugLocalPf
import Definitions.hex_83.hex_c0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAugInjPf
import Theorems.hex_a0.hex_e6.Thm_LateralTheory_CohomologicalPurity_TubeCut_EtaleAugInj_of_openCovSieve
import Theorems.hex_95.hex_d8.Thm_LateralTheory_CohomologicalPurity_TubeCut_etaleOpenCovSieve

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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut
namespace LateralTheory.CohomologicalPurity.TubeCut
theorem _root_.solution (ha : EtaleAugInjAt) : LeafAugInj := EtaleAugInj_of_openCovSieve etaleOpenCovSieve ha
end LateralTheory.CohomologicalPurity.TubeCut
