-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.C.extWeak
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:28:52.003454+00:00
-- url     : https://prove2.me/submissions/37337dae-730f-4900-9c79-8af3cfd01de2

import Definitions.hex_a0.hex_a4.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtCut
import Definitions.hex_59.hex_08.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_HoloWeak
import Definitions.hex_d0.hex_d9.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_MollifyEqConvolution
import Definitions.hex_64.hex_24.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtWeakA
import Definitions.hex_e5.hex_08.Def_ReciprocityTheory_L2DbarEstimates_WeakHolomorphy_ExtWeak
import Theorems.hex_52.hex_b7.Thm_ReciprocityTheory_L2DbarEstimates_C_extWeak_of_smooth
import Theorems.hex_61.hex_53.Thm_ReciprocityTheory_L2DbarEstimates_C_holo_contDiffOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.C
open MeasureTheory Metric Set Filter Topology Complex
open scoped ENNReal ContDiff
variable {n : ℕ}
namespace ReciprocityTheory.L2DbarEstimates.C
theorem _root_.solution : ExtWeakStatement := by
  intro n Ω F u hΩ hF hu hu2
  exact extWeak_of_smooth hΩ hF
    (fun z hz => (holo_contDiffOn hΩ hF).contDiffAt (hΩ.mem_nhds hz)) hu hu2
end ReciprocityTheory.L2DbarEstimates.C
