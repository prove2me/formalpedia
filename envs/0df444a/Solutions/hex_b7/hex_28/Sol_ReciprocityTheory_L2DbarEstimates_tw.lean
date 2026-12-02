-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:00.204865+00:00
-- url     : https://prove2.me/submissions/46432c44-ac33-4d89-8718-00f14195a6a2

import Definitions.hex_59.hex_37.Def_ReciprocityTheory_L2DbarEstimates_JacobianInterpolationStatement
import Definitions.hex_18.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Imports
import Definitions.hex_24.hex_96.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_InhHasFDerivAtNormSq
import Definitions.hex_9f.hex_47.Def_ReciprocityTheory_L2DbarEstimates_Mollifiers_Imports
import Definitions.hex_bb.hex_7a.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_Imports
import Definitions.hex_a8.hex_3f.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_RegBall
import Definitions.hex_53.hex_2f.Def_ReciprocityTheory_L2DbarEstimates_MinimalSolutions_HilbertLemmas
import Definitions.hex_1f.hex_8a.Def_ReciprocityTheory_L2DbarEstimates_BasicIdentity_ImportsAlt
import Definitions.hex_c7.hex_91.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_HStatementOf
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
import Definitions.hex_b7.hex_b5.Def_ReciprocityTheory_L2DbarEstimates_SkodaWeights_Imports
import Definitions.hex_fb.hex_25.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_Imports
import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Theorems.hex_41.hex_82.Thm_ReciprocityTheory_L2DbarEstimates_regMAll
import Theorems.hex_91.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_hormander
import Theorems.hex_5c.hex_f5.Thm_ReciprocityTheory_L2DbarEstimates_F_holoClosedNeed
import Theorems.hex_b5.hex_a1.Thm_ReciprocityTheory_L2DbarEstimates_F_hormander
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates
open MeasureTheory
namespace ReciprocityTheory.L2DbarEstimates
theorem _root_.solution (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : TWStatement n M :=
  I.tw n M (hormander n M) (F.holoClosedNeed n M (regMAll n M))
end ReciprocityTheory.L2DbarEstimates
