-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ChartChangeLocalOnZero_hessC_add_smul_log_norm_bb2b58375354
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:22:53.931213+00:00
-- url     : https://prove2.me/submissions/77473b8e-d85f-4aa6-a655-ab81c85312ee

import Mathlib
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_30.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartChangeLocal
import Definitions.hex_90.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PPosPartLocal
import Definitions.hex_08.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartChangeLocal
import Theorems.hex_f8.hex_02.Thm_P2M_ReciprocityTheory_AnForm_A_hessC_congr__aa19fc468bd1
import Theorems.hex_ae.hex_a9.Thm_ReciprocityTheory_AnForm_A_exists_re_analytic_eq_log_norm
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_AnForm_A_hessC_add_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.ChartChangeLocalOnZero
variable {D : ℕ}
namespace GroundTheory.Heights₂.Heights.ChartChangeLocalOnZero
theorem _root_.solution (ψ : (Fin D → ℂ) → ℝ) (h : (Fin D → ℂ) → ℂ) (c : ℝ) (z : Fin D → ℂ)
    (hψ : ContDiffAt ℝ 2 ψ z) (hh : AnalyticAt ℂ h z) (hz : h z ≠ 0) :
    ReciprocityTheory.AnForm.hessC (fun w => ψ w + c * Real.log ‖h w‖) z = ReciprocityTheory.AnForm.hessC ψ z := by
  obtain ⟨G, hG, heq⟩ := ReciprocityTheory.AnForm.A.exists_re_analytic_eq_log_norm h z hh hz
  have h1 : (fun w => ψ w + c * Real.log ‖h w‖) =ᶠ[𝓝 z] fun w => ψ w + ((c : ℂ) * G w).re :=
    heq.mono fun w hw => by
      simp only at hw
      show ψ w + c * Real.log ‖h w‖ = ψ w + ((c : ℂ) * G w).re
      rw [hw, Complex.re_ofReal_mul]
  rw [ReciprocityTheory.AnForm.A.hessC_congr' h1]
  exact ReciprocityTheory.AnForm.A.hessC_add_re_analytic ψ (fun w => (c : ℂ) * G w) z hψ
    (analyticAt_const.mul hG)
end GroundTheory.Heights₂.Heights.ChartChangeLocalOnZero
