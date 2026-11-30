-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.numericalComparisonUniform_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:32:30.664052+00:00
-- url     : https://prove2.me/submissions/ef11bf33-d3a9-4f34-bb68-e899dd56e4f8

import Definitions.hex_e3.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NeSumLe
import Definitions.hex_25.hex_bd.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceLinearCombinationLe
import Theorems.hex_d1.hex_10.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_price_threshold_ge_nine
import Theorems.hex_06.hex_b9.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ne_priceThreshold
import Theorems.hex_5e.hex_8b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_need3_of
import Theorems.hex_f4.hex_62.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_numerical_closed_of_threshold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hS : nd_NeedSize) : Formalism.MainNotions.FormalGroupSystem.NumericalComparisonUniform :=
  numerical_closed_of_threshold priceThreshold price_threshold_ge_nine (nc_need3_of priceThreshold hS ne_priceThreshold)
end Formalism.MainNotions.FormalGroupSystem.Pf
