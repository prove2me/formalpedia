-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.hormander
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:13:37.930778+00:00
-- url     : https://prove2.me/submissions/9f1a118e-fc12-441b-9dc6-aac3102af8ed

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
import Theorems.hex_2d.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_B_kernel_std
import Theorems.hex_94.hex_98.Thm_ReciprocityTheory_L2DbarEstimates_B_moll_graph
import Theorems.hex_21.hex_d7.Thm_ReciprocityTheory_L2DbarEstimates_B_moll_smooth
import Theorems.hex_e6.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_B_moll_support
import Theorems.hex_36.hex_13.Thm_ReciprocityTheory_L2DbarEstimates_C_reg
import Theorems.hex_d3.hex_23.Thm_ReciprocityTheory_L2DbarEstimates_E_ap
import Theorems.hex_fe.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_E_tStarIbp
import Theorems.hex_ed.hex_70.Thm_ReciprocityTheory_L2DbarEstimates_F_hStatement_of
import Theorems.hex_90.hex_cd.Thm_ReciprocityTheory_L2DbarEstimates_chain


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
theorem _root_.solution (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] : HStatement n M :=
  F.hStatement_of n M (E.ap n M) (E.tStarIbp n M) (chain n M) C.reg
    (B.moll_graph (V n) volume ℝ) (B.moll_smooth (V n) volume) (B.moll_support (V n) volume)
    (B.kernel_std (V n) volume)
end ReciprocityTheory.L2DbarEstimates
