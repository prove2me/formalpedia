-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LineChainProof.src_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T16:00:42.753143+00:00
-- url     : https://prove2.me/submissions/c8c7dbe5-894a-459b-a8d2-fb4b30f66e0e

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
theorem _root_.solution {u g : ℝ → ℂ} (R : ℝ) (hu : Continuous u) (hg : Continuous g) :
    Continuous (src R u g) := by
  unfold src
  have : Continuous fun t => (g t * (starRingEnd ℂ) (u t)).re :=
    Complex.continuous_re.comp (hg.mul (Complex.continuous_conj.comp hu))
  exact (by fun_prop : Continuous fun t : ℝ => 2 * Real.exp (2 * R * t)).mul this
end GlobalTheory.CompanionTheory.LineChainProof
