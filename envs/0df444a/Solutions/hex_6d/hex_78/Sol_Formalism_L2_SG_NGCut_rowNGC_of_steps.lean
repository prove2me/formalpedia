-- Prove2me | solution 1 for Formalism.L2.SG.NGCut.rowNGC_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:11:55.594562+00:00
-- url     : https://prove2.me/submissions/698bc305-a629-4a3e-af8e-29d8a8b5038d

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Theorems.hex_2c.hex_d3.Thm_Formalism_L2_SG_NGCut_ngCut2C_of_steps
import Theorems.hex_4b.hex_6a.Thm_Formalism_L2_SG_NGData_counting_bound_of_joint_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGCut
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGCut
theorem _root_.solution (hR : PN.RowNGJoint) (hCh : PN.NGChain) (hB : StepConstants) (hS : StepSizes) (hC : StepClass)
    (hN : StepNormals) (hP : StepPoints) (hH : StepHeight) (hA : StepAnalytic) : RowNGC := by
  exact Formalism.L2.SG.NGData.counting_bound_of_joint_chain hR hCh (ngCut2C_of_steps hB hS hC hN hP hH hA)
end Formalism.L2.SG.NGCut
