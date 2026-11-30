-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.stepDu_of_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:42:20.939422+00:00
-- url     : https://prove2.me/submissions/978e2104-883f-4371-81d5-25ef55df9ffa

import Definitions.hex_29.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_StepLiftG
import Definitions.hex_0d.hex_7f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_FormInverseCounting_HatZSecondProjTranspose
import Theorems.hex_2f.hex_c6.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepDuF_of
import Theorems.hex_11.hex_96.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_gramUnit_split_holds
import Theorems.hex_5b.hex_4a.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_stepDu_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution (hL : StepLiftG) : StepDu := stepDu_of gramUnit_split_holds (stepDuF_of hL)
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
