-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_chartLat_subset_chartLatQ_773f82982914
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:34:18.864512+00:00
-- url     : https://prove2.me/submissions/52bd807b-c489-46d3-8883-4f2965adb6fb

import Mathlib
import Definitions.hex_d6.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartLatRank
import Definitions.hex_92.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDenominator
import Definitions.hex_9e.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartLatRank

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    [CharZero Ω] (y : (Σ k, ι k) → Ω) (a : K → ℤ) (n : ℕ) {s : Ω} (hs : s ∈ chartLat y a n) :
    s ∈ chartLatQ y a n := by
  intro c hc
  have hle : chartRingZ y c ≤ (chartRingQ y c).restrictScalars ℤ :=
    Algebra.adjoin_le (Algebra.subset_adjoin (R := ℚ))
  exact hle (hs c hc)
end GroundTheory.Heights₂.Heights.HilbertSamuel
