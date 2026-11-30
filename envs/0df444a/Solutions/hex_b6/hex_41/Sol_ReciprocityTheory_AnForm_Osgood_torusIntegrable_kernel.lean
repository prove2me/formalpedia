-- Prove2me | solution 1 for ReciprocityTheory.AnForm.Osgood.torusIntegrable_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:06:58.275908+00:00
-- url     : https://prove2.me/submissions/35956f4f-9dd7-420e-b4cf-2317000db293

import Mathlib
import Definitions.hex_20.hex_b0.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_OsgoodA
import Theorems.hex_6f.hex_1a.Thm_ReciprocityTheory_AnForm_Osgood_torusMap_sub_ne
import Theorems.hex_b8.hex_20.Thm_ReciprocityTheory_AnForm_Osgood_continuous_torusMap
import Theorems.hex_c3.hex_35.Thm_ReciprocityTheory_AnForm_Osgood_continuous_comp_torusMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.Osgood
open Complex Metric MeasureTheory Set Filter Topology
open scoped Real
namespace ReciprocityTheory.AnForm.Osgood
theorem _root_.solution {n : ℕ} {f : (Fin n → ℂ) → ℂ} {c z : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ∀ ζ ∈ closedBall c r, DifferentiableAt ℂ f ζ) (hz : z ∈ ball c r) :
    TorusIntegrable (fun ζ => (∏ i, (ζ i - z i)⁻¹) * f ζ) c (fun _ => r) := by
  have hK : Continuous fun θ => ∏ i, (torusMap c (fun _ => r) θ i - z i)⁻¹ := by
    refine continuous_finsetProd Finset.univ fun i _ => ?_
    refine Continuous.inv₀ ?_ ?_
    · exact ((continuous_apply i).comp (continuous_torusMap c r)).sub continuous_const
    · intro θ
      exact torusMap_sub_ne hr hz θ i
  have hcont : Continuous fun θ =>
      (∏ i, (torusMap c (fun _ => r) θ i - z i)⁻¹) * f (torusMap c (fun _ => r) θ) :=
    hK.mul (continuous_comp_torusMap hr.le hf)
  unfold TorusIntegrable
  exact hcont.continuousOn.integrableOn_compact isCompact_Icc
end ReciprocityTheory.AnForm.Osgood
