-- Prove2me | solution 1 for GlobalTheory.CurveDens.partial_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:25:15.530099+00:00
-- url     : https://prove2.me/submissions/192948de-445f-4bcc-b327-6c47aae03504

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMeasureDensityExistsStatement
import Definitions.hex_14.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityInequalityLogOneSubCosSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CurveDens
variable {Y : Type} [MeasurableSpace Y] {ν : Measure Y}
namespace GlobalTheory.CurveDens
theorem _root_.solution {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    0 ≤ ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1) ∧
      ∑ n ∈ Finset.range N, x ^ (n + 1) / ((n : ℝ) + 1) ≤ -Real.log (1 - x) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg h0])
  have hn : ∀ n : ℕ, 0 ≤ x ^ (n + 1) / ((n : ℝ) + 1) := fun n => by positivity
  refine ⟨Finset.sum_nonneg fun n _ => hn n, ?_⟩
  rw [← hs.tsum_eq]
  exact hs.summable.sum_le_tsum _ fun n _ => hn n
end GlobalTheory.CurveDens
