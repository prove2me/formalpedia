-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_sum_integral_d1865ed82616
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:38:34.676272+00:00
-- url     : https://prove2.me/submissions/956d00f3-3b81-43d1-ba6c-9e7f713ed136

import Mathlib
import Definitions.hex_f6.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSupBoundCount
import Definitions.hex_41.hex_1c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSupBoundBlock
import Definitions.hex_84.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SupBoundCountIntegrals

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology Matrix
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
theorem _root_.solution {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ} (a b : Fin r → Fin r → ℝ)
    (g : Fin r → Fin r → X → ℝ) (hg : ∀ k l, Integrable (g k l) μ) :
    ∑ k, ∑ l, a k l * (∫ x, g k l x ∂μ) * b k l = ∫ x, ∑ k, ∑ l, a k l * g k l x * b k l ∂μ := by
  rw [integral_finset_sum _ fun k _ => integrable_finset_sum _ fun l _ => ((hg k l).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_finset_sum _ fun l _ => ((hg k l).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_mul_const, integral_const_mul]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SupBoundCount
