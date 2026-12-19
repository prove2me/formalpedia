-- Prove2me | solution 1 for DiscreteGroups.T1.G.thetaFixOf_of_lit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:10:56.633776+00:00
-- url     : https://prove2.me/submissions/3d70e30b-bb3f-475a-89aa-295a927c109f

import Definitions.hex_a6.hex_b2.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaAMulPhiU
import Definitions.hex_45.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
import Definitions.hex_b7.hex_a2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CuspRapidDecayGL_CuspRapidDecaySiegelGL
import Definitions.hex_74.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_FiniteGLInvariants_AffineLieInvariants_Imports
import Definitions.hex_10.hex_b8.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CuspidalMultiplicityOne_Bridge
import Definitions.hex_42.hex_f7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_ThetaFixOfOfMult
import Theorems.hex_92.hex_80.Thm_DiscreteGroups_T1_G_thetaFixOf_of_mult
import Theorems.hex_31.hex_6f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_T1
import Theorems.hex_c8.hex_a0.Thm_PositivityTheory_Lit1_cuspidalMultiplicityOne_of_lit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G
namespace DiscreteGroups.T1.G
theorem _root_.solution (h : PositivityTheory.Lit1.CuspidalMultiplicityOneLit) : PositivityTheory.Rg.BcB.Desc.ThetaFixOf :=
  thetaFixOf_of_mult (PositivityTheory.Lit1.cuspidalMultiplicityOne_of_lit h)
end DiscreteGroups.T1.G
