-- Prove2me | solution 1 for Formalism.MainNotions.RT.PeriodPointConditions.point_period_eventually_of_conditional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:18:59.326156+00:00
-- url     : https://prove2.me/submissions/7c873a3d-04b3-4acd-907a-8ebdebfcb827

import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
import Definitions.hex_0b.hex_b5.Def_Formalism_LocalToGlobal_HermitianForms_TiedSym
import Definitions.hex_74.hex_5b.Def_Formalism_LocalToGlobal_HermitianForms_BothSym
import Definitions.hex_fc.hex_69.Def_Formalism_SharpRestriction_Divisibility_StatementFT_PeriodPointConditions
import Theorems.hex_53.hex_4e.Thm_Formalism_MainNotions_RT_PeriodPointConditions_point_period_of_conditional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RT Formalism.MainNotions.RT.PeriodPointConditions
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
attribute [local instance] MemberForms.clsPFin
variable {eps : ℝ} (Fm : FamP eps)
namespace Formalism.MainNotions.RT.PeriodPointConditions
theorem _root_.solution (h : PointPeriodConditionalFamily Fm) (t : TieF Fm) :
    DIV.Ev Fm fun x hx i => WeightDegreeSizes.MemberChainIntegral (Fm.D x i) ∧ WeightDegreeSizes.TwistedChainIntegral (Fm.D x i) (Fm.ex x hx i).tw ∧
      WeightDegreeSizes.PeriodClassSumWeyl (Fm.D x i) ∧ WeightDegreeSizes.TwistedPeriodIntegral (Fm.D x i) (Fm.X x i) (Fm.ex x hx i).tw := by
  obtain ⟨x0, hx0⟩ := h
  obtain ⟨x1, hx1⟩ := t
  refine ⟨max x0 x1, fun x hle hx i => ?_⟩
  exact point_period_of_conditional (hx0 x (le_trans (le_max_left _ _) hle) hx i) (hx1 x hx (le_trans (le_max_right _ _) hle) i)
end Formalism.MainNotions.RT.PeriodPointConditions
