-- Prove2me | solution 1 for GlobalTheory.ArithHeightModel.mem_smallSec_trivShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T08:50:14.64406+00:00
-- url     : https://prove2.me/submissions/ef10fd22-1386-4ffc-b9f6-4a7576fb7df3

import Mathlib
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_aa.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolumeBallOne
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V cHess leviV wd wdb bas)
open GlobalTheory.Points GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff ENNReal
open GlobalTheory GlobalTheory.ArithHeightModel
variable {k : Type} [CommRing k] {σ : k →+* ℂ} {D : ℕ}
namespace GlobalTheory.ArithHeightModel
theorem _root_.solution (t : ℝ) (s : (trivShift k t).B.Sec) :
    s ∈ (trivShift k t).smallSec ↔
      ∀ σ (y : CxPts (𝟙 (Sp k)) σ), ‖ev _ σ ⊤ (s.f PUnit.unit) y‖ ≤ Real.exp t := by
  refine forall₂_congr fun σ y => ?_
  change ‖ev _ σ ⊤ (s.f PUnit.unit) y‖ ^ 2 * Real.exp (-(0 + 2 * t)) ≤ 1 ↔ _
  rw [zero_add, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul, two_mul, Real.exp_add, ← sq,
    sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le]
end GlobalTheory.ArithHeightModel
