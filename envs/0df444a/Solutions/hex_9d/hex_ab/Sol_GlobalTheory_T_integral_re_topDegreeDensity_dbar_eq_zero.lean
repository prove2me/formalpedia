-- Prove2me | solution 1 for GlobalTheory.T.integral_re_topDegreeDensity_dbar_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:11.054868+00:00
-- url     : https://prove2.me/submissions/fb297561-319e-407c-a1ff-1b2f4a1df309

import Mathlib
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralReTopDegreeDensityDbarEqZeroStatement
import Theorems.hex_da.hex_94.Thm_GlobalTheory_CxForm_integral_re_dens_dbarAt_eq_zero
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (F : V n → GlobalTheory.CxForm.Alt n), (∀ S, ContDiff ℝ 1 (fun v => (GlobalTheory.CxForm.bas n).repr (F v) S)) → HasCompactSupport F → ∫ v, (GlobalTheory.CxForm.dens (GlobalTheory.CxForm.dbarAt F v)).re = 0 := by
  first | exact @GlobalTheory.CxForm.integral_re_dens_dbarAt_eq_zero | exact GlobalTheory.CxForm.integral_re_dens_dbarAt_eq_zero | (intros; apply GlobalTheory.CxForm.integral_re_dens_dbarAt_eq_zero <;> assumption)
end _root_.GlobalTheory.T
