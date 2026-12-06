-- Prove2me | solution 1 for GlobalTheory.TautDensity.ofReal_u
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:13.710968+00:00
-- url     : https://prove2.me/submissions/219b2e75-bf1d-43cf-bc1a-9988986f228e

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMatrixGreenValue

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder
open GlobalTheory GlobalTheory.TautDensity
namespace GlobalTheory.TautDensity
theorem _root_.solution (z : ReciprocityTheory.L2DbarEstimates.V 1) :
    ((ArithHeightModel.u z : ℝ) : ℂ) = 1 + z 0 * starRingEnd ℂ (z 0) := by
  rw [Complex.mul_conj, Complex.normSq_apply, ArithHeightModel.u]
  push_cast; ring
end GlobalTheory.TautDensity
