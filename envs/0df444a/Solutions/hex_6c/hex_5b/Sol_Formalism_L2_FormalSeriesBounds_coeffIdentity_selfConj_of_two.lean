-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.coeffIdentity_selfConj_of_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:17.282669+00:00
-- url     : https://prove2.me/submissions/75e8c0bb-49f8-4388-ab0c-3ef7d580caec

import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfFourOpen
import Definitions.hex_89.hex_99.Def_Formalism_SharpRestriction_GrowthBounds_PsOfIntS
import Definitions.hex_8d.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_RescaleInV
import Definitions.hex_11.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentitySelfConjOfTwo
import Theorems.hex_24.hex_a1.Thm_Formalism_L2_FormalSeriesBounds_r1sHInt_holds
import Theorems.hex_41.hex_e8.Thm_Formalism_L2_FormalSeriesBounds_r1sHResc_holds
import Theorems.hex_32.hex_fc.Thm_Formalism_L2_FormalSeriesBounds_coeffIdentity_selfConj_of_four_open


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution (hHL : GaugeLeadingTermLinear) (hGe : GenericPointUnitCongruence) : CoefficientIdentitySelfConjugate :=
  coeffIdentity_selfConj_of_four_open hHL r1sHResc_holds r1sHInt_holds hGe
end Formalism.L2.FormalSeriesBounds
