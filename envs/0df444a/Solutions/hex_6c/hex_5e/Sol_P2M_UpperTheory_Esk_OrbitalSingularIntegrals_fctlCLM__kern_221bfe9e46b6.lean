-- Prove2me | solution 1 for P2M_UpperTheory_Esk_OrbitalSingularIntegrals_fctlCLM__kern_221bfe9e46b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T22:49:56.00043+00:00
-- url     : https://prove2.me/submissions/51de8021-173a-4d7c-b8bc-65081c811cd0

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_27.hex_f5.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ContinuousCompTorusMap
import Theorems.hex_1b.hex_d3.Thm_P2M_UpperTheory_Esk_OrbitalSingularIntegrals_cauchy__d10ea1adaa15
import Theorems.hex_93.hex_87.Thm_ReciprocityTheory_AnForm_Osgood_cubeProj_of_mem
import Theorems.hex_5d.hex_e6.Thm_ReciprocityTheory_AnForm_Osgood_kern_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Esk UpperTheory.Esk.OrbitalSingularIntegrals
open Complex Metric MeasureTheory Set Filter Topology ReciprocityTheory.AnForm.Osgood
open scoped Real
variable {n : ℕ}
namespace UpperTheory.Esk.OrbitalSingularIntegrals
theorem _root_.solution {c z : Fin n → ℂ} {r : ℝ} (hr : 0 < r) {f : (Fin n → ℂ) → ℂ}
    (hf : SepHol f (closedBall c r)) (hz : z ∈ ball c r) :
    fctlCLM' c r f (continuous_comp_torusMap' hr.le hf.1) (kern c r z) = (2 * π * I) ^ n * f z := by
  rw [← cauchy' n f c r hr hf z hz]
  show fctl c r f (kern c r z) = _
  unfold fctl torusIntegral
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  simp only [jac, kern_apply hr hz, cubeProj_of_mem hθ, smul_eq_mul]
  ring
end UpperTheory.Esk.OrbitalSingularIntegrals
