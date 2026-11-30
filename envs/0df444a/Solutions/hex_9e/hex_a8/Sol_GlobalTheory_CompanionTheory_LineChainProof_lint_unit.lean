-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.lint_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:00:14.025168+00:00
-- url     : https://prove2.me/submissions/4ed8d1d9-1832-4578-ac2e-5b39ba99e54f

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
namespace GlobalTheory.CompanionTheory.LineChainProof
theorem _root_.solution {u : ℝ → ℂ} (hu : Continuous u) :
    ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2) = ∫⁻ t in Ioc (0 : ℝ) 1, ‖u t‖ₑ ^ 2 := by
  have i : IntegrableOn (fun t => ‖u t‖ ^ 2) (Ioc (0 : ℝ) 1) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  rw [ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun t => by positivity)]
  refine lintegral_congr fun t => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
end GlobalTheory.CompanionTheory.LineChainProof
