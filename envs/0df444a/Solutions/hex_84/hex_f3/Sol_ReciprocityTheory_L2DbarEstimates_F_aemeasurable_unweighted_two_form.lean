-- Prove2me | solution 1 for ReciprocityTheory.L2DbarEstimates.F.aemeasurable_unweighted_two_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-25T14:30:58.68979+00:00
-- url     : https://prove2.me/submissions/1923d951-4f47-4a9e-9b3c-e9af3e913714

import Definitions.hex_4d.hex_e2.Def_ReciprocityTheory_L2DbarEstimates_Localization_UnweightBackStatement
import Definitions.hex_83.hex_f9.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_Imports
import Definitions.hex_52.hex_aa.Def_ReciprocityTheory_L2DbarEstimates_Localization_LocalizeA
import Theorems.hex_68.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_F_continuous_two_form_norm_sq
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal InnerProductSpace ComplexConjugate ContDiff
noncomputable section
namespace ReciprocityTheory.L2DbarEstimates.F
theorem _root_.solution {M : Type*} [MeasurableSpace M] {n : ℕ} (μ : Measure M)
    (σ : M → Fin n → Fin n → ℂ) (h : AEStronglyMeasurable σ μ) :
    AEMeasurable (fun x => ENNReal.ofReal (sq2 n (σ x) * Real.exp (-(fun _ : M => (0 : ℝ)) x))) μ := by
  simp only [neg_zero, Real.exp_zero, mul_one]
  exact ((continuous_two_form_norm_sq n).comp_aestronglyMeasurable h).aemeasurable.ennreal_ofReal
end ReciprocityTheory.L2DbarEstimates.F
