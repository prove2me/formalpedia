-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.detTwK_uni
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:16.184151+00:00
-- url     : https://prove2.me/submissions/03be2851-8760-405f-ad83-9a646c19579b

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) (hg : MtwUni g) :
    detTwK lam g = 1 := by
  unfold Formalism.L2.DIV.detTwK Formalism.BasicNotions.detPow
  refine Finset.prod_eq_one (fun τ _ => ?_)

  have hd : Matrix.GeneralLinearGroup.det (g τ) = 1 := by
    ext
    rw [Matrix.GeneralLinearGroup.val_det_apply,
      Matrix.det_of_upperTriangular (fun i j hij => (hg τ).1 i j hij)]
    simp [(hg τ).2]
  rw [hd, _root_.one_zpow, Units.val_one]
end PI.HwFix.UnitaryGroupMassFormula
