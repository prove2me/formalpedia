-- Prove2me | solution 1 for GlobalTheory.JSW.fderiv_chart_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:51.968306+00:00
-- url     : https://prove2.me/submissions/44d0892f-4bc0-430a-9f26-0d81fff7b970

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_8c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivChartEqOf
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_22.hex_f0.Thm_GlobalTheory_CuspRep_val_mem_invSet
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW
theorem _root_.solution (φ : Sm E a) (g : GA E a) (y : GL (Fin a) (Cinf E)) (W : Lie E a) :
    fderiv ℝ (chart φ.1 g) (toL y.val) (rmul (toL y.val) W) =
      lieD (toL ((y⁻¹).val * Matrix.of W * y.val)) φ.1 (g * infGL E a y) := by
  rw [← chart_val (lieD _ φ.1), chart_lieD φ.2 _ g (val_mem_invSet y)]
  congr 1
  change Matrix.of W * y.val = y.val * ((y⁻¹).val * Matrix.of W * y.val)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
end GlobalTheory.JSW
