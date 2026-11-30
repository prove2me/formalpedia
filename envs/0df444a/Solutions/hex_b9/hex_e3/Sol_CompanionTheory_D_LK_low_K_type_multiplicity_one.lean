-- Prove2me | solution 1 for CompanionTheory.D.LK.low_K_type_multiplicity_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:03:37.569434+00:00
-- url     : https://prove2.me/submissions/41303622-61b8-4001-afad-5da1acbaaf59

import Definitions.hex_20.hex_1f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneUnconditional
import Definitions.hex_cf.hex_a7.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_Bridge
import Definitions.hex_d2.hex_e3.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneFock
import Theorems.hex_2f.hex_9f.Thm_CompanionTheory_D_LK_low_K_type_multiplicity_one_of
import Theorems.hex_4a.hex_78.Thm_CompanionTheory_D_LK_low_K_type_multiplicity_one_unconditional


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.LK
namespace CompanionTheory.D.LK
theorem _root_.solution : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne := low_K_type_multiplicity_one_of low_K_type_multiplicity_one_unconditional
end CompanionTheory.D.LK
