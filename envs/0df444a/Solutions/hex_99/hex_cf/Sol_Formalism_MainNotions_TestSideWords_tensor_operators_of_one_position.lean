-- Prove2me | solution 1 for Formalism.MainNotions.TestSideWords.tensor_operators_of_one_position
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T03:57:18.915987+00:00
-- url     : https://prove2.me/submissions/aeefcabf-f3d6-4cab-8665-3e9bfd6285f8

import Definitions.hex_ca.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RowWtSpan
import Definitions.hex_b5.hex_2d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RowLetter
import Definitions.hex_12.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OnePos
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_b4.hex_d5.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AdjointTensorOfSingleValid
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Definitions.hex_75.hex_d4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_TransposeWords_FormCoreSK
import Definitions.hex_82.hex_2c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OpWords
import Definitions.hex_0c.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_OpBound
import Definitions.hex_37.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_OperatorWeightBoundHolds
import Theorems.hex_7a.hex_ac.Thm_Formalism_L2_G_Model_TS_Top_fockRBlock
import Theorems.hex_73.hex_ea.Thm_adjointTensorOfSingle_valid


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.GradedWeylDivisibility
namespace Formalism.MainNotions.TestSideWords
theorem _root_.solution (h : Formalism.MainNotions.TestSideCounting.OnePos) : Formalism.MainNotions.TestSideCounting.TenOp :=
  adjointTensorOfSingle_valid Formalism.L2.G.Model.TS.Top.fockRBlock h
end Formalism.MainNotions.TestSideWords
