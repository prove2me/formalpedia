-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_localShell_lintegral_comp_le_2ae2e4a5bed8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:58:05.042512+00:00
-- url     : https://prove2.me/submissions/aa5f212f-0e70-43fc-af3d-ce7113e51b93

import Mathlib
import Definitions.hex_23.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocalShell
import Definitions.hex_eb.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsShellPolar
import Definitions.hex_77.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PLocalShell

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] {N : Set E} {f : E → E} {f' : E → E →L[ℝ] E} (hN : MeasurableSet N)
    (hf' : ∀ z ∈ N, HasFDerivWithinAt f (f' z) N z) (hf : InjOn f N) {j : ℝ} (hj : 0 < j)
    (hJ : ∀ z ∈ N, j ≤ |(f' z).det|) (g : E → ENNReal) :
    ∫⁻ z in N, g (f z) ∂μ ≤ ENNReal.ofReal j⁻¹ * ∫⁻ u in f '' N, g u ∂μ := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hN hf' hf g]
  calc ∫⁻ z in N, g (f z) ∂μ
      = ENNReal.ofReal j⁻¹ * (ENNReal.ofReal j * ∫⁻ z in N, g (f z) ∂μ) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hj.le), inv_mul_cancel₀ hj.ne',
          ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal j⁻¹ * ∫⁻ z in N, ENNReal.ofReal |(f' z).det| * g (f z) ∂μ := by
        gcongr
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' hN fun z hz => by gcongr; exact hJ z hz
end GroundTheory.Heights₂.Heights.EffectiveHS
