-- Prove2me | solution 1 for Formalism.L2.G.Model.TS.formCoreSKX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:59:54.824934+00:00
-- url     : https://prove2.me/submissions/bc439074-d35f-4aae-8b7f-17873e998c4b

import Definitions.hex_01.hex_61.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TestSideFinal
import Definitions.hex_8c.hex_3c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FormCoreSKXOf
import Theorems.hex_e3.hex_14.Thm_Formalism_L2_G_Model_TS_formCoreGX_of
import Theorems.hex_71.hex_03.Thm_Formalism_L2_G_Model_TS_formCoreSKX_of
import Theorems.hex_65.hex_e1.Thm_Formalism_L2_G_Model_TS_Top_dualWeylIn
import Theorems.hex_1e.hex_3d.Thm_Formalism_L2_G_Model_TS_Top_fockRBilin
import Theorems.hex_2c.hex_ff.Thm_Formalism_L2_G_Model_TS_Top_fockRRowAct
import Theorems.hex_e3.hex_c2.Thm_Formalism_L2_G_Model_TS_Top_hWNorm
import Theorems.hex_91.hex_99.Thm_Formalism_L2_G_Model_TS_Top_nondegK
import Theorems.hex_c0.hex_17.Thm_Formalism_L2_G_Model_TS_Top_weylPair


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model Formalism.L2.G.Model.TS
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.InvariantFactorPaths.INST
namespace Formalism.L2.G.Model.TS
theorem _root_.solution : FormCoreSKX := by
  exact formCoreSKX_of (formCoreGX_of Top.fockRBilin Top.fockRRowAct Top.hWNorm Top.weylPair Top.dualWeylIn Top.nondegK)
end Formalism.L2.G.Model.TS
