-- Prove2me | solution 1 for GlobalTheory.normSq_mul_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:48:54.255809+00:00
-- url     : https://prove2.me/submissions/5d488c5e-2294-430d-968a-e73f5abf66c0

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff TensorProduct
open GlobalTheory
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ}
open CxPts
namespace GlobalTheory
theorem _root_.solution {u : ℂ} (hu : u ≠ 0) (s : ℂ) (φ : ℝ) :
    ‖u * s‖ ^ 2 * Real.exp (-(φ + Real.log (‖u‖ ^ 2))) = ‖s‖ ^ 2 * Real.exp (-φ) := by
  have hu' : 0 < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  rw [norm_mul, mul_pow, neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hu']
  field_simp
end GlobalTheory
