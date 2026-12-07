-- Prove2me | solution 1 for GlobalTheory.CurveDens.green_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T18:22:23.887794+00:00
-- url     : https://prove2.me/submissions/34b72ccf-28e6-4e18-9b40-081879e2f92e

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_57.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEqStatement
import Definitions.hex_24.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsC1DensityForLinePairStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartwiseC1DensityOfCompatibleStatement
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarQuotientFormBoundStatement
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBound
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CurveDens
open GlobalTheory.Twist (resM)
namespace GlobalTheory.CurveDens
theorem _root_.solution (π A B v bc bc' ch ch' lA lB x y N : ℝ) (n : ℕ) (hπ : π ≠ 0) (hA : 0 < A)
    (hB : 0 < B) (hN : N = v * A * B) (hx : x = (A * B - N) * (π * bc))
    (hy : y = (B * A - N) * (π * bc')) (hc : ch = -lA / π) (hc' : ch' = -lB / π) :
    v ^ (n + 1) * (ch - ch') + (n + 1) * v ^ n * (1 - v) * (bc - bc') =
      -(1 / π) * ((n + 1) * (N / (A * B)) ^ n * ((y - x) / (A * B)) +
        (N / (A * B)) ^ (n + 1) * (lA - lB)) := by
  have e : N / (A * B) = v := by rw [hN]; field_simp
  rw [e, hx, hy, hN, hc, hc']
  field_simp
  ring
end GlobalTheory.CurveDens
