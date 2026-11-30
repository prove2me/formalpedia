-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.iint_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:44.960015+00:00
-- url     : https://prove2.me/submissions/825d0b03-f107-4f23-8c01-5e80f413e521

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution {f : ℝ → ℝ} (hf : Continuous f) (h0 : ∀ t, 0 ≤ f t) {S T : ℝ} (hS : 0 ≤ S)
    (hST : S ≤ T) : ∫ t in (0 : ℝ)..S, f t ≤ ∫ t in (0 : ℝ)..T, f t :=
  intervalIntegral.integral_mono_interval le_rfl hS hST (ae_of_all _ h0)
    (hf.intervalIntegrable _ _)
end GlobalTheory.CompanionTheory.LineChainProof
