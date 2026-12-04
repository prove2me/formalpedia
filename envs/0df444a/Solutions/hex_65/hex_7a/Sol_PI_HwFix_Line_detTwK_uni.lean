-- Prove2me | solution 1 for PI.HwFix.Line.detTwK_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:39:16.405148+00:00
-- url     : https://prove2.me/submissions/290991ea-394a-4b6d-87c6-8b0ff1c41a8a

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_95.hex_a3.Thm_PI_WGB_det_unitri_A
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) (hg : MtwUni g) : detTwK lam g = 1 := by
  unfold detTwK
  refine Finset.prod_eq_one fun σ _ => ?_
  unfold detPow
  rw [PI.WGB.det_unitri_A n (g σ) (hg σ).1 (hg σ).2]
  simp
end PI.HwFix.Line
