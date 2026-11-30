-- Prove2me | solution 1 for Formalism.L2.Th1.D.chain_nonvacuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:21:19.739712+00:00
-- url     : https://prove2.me/submissions/ce2845ac-6b10-47f9-b586-dd95a1a950b5

import Definitions.hex_aa.hex_ab.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementN
import Definitions.hex_ff.hex_58.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KurComplete
import Definitions.hex_a9.hex_60.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_KernelFromKOne
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_79.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_NonVac
import Theorems.hex_ee.hex_94.Thm_Formalism_L2_Th1_D_ChainWitness_fullWitness
import Theorems.hex_77.hex_3a.Thm_Formalism_L2_Th1_D_fOfBetaHyp
import Theorems.hex_1e.hex_2e.Thm_Formalism_L2_Th1_D_kurComplete
import Theorems.hex_3b.hex_9f.Thm_Formalism_L2_Th1_D_kurFrob
import Theorems.hex_0e.hex_6e.Thm_Formalism_L2_Th1_D_kurRoots
import Theorems.hex_12.hex_2a.Thm_Formalism_L2_Th1_D_trDualExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
namespace Formalism.L2.Th1.D
theorem _root_.solution : ChainNonVacuous := fun l _ hl ν r0 r1 _ =>
  ChainWitness.fullWitness kurFrob kurRoots kurComplete trDualExists fOfBetaHyp l hl ν r0 r1
end Formalism.L2.Th1.D
