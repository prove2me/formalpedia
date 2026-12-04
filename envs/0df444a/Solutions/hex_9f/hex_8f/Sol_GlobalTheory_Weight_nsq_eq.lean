-- Prove2me | solution 1 for GlobalTheory.Weight.nsq_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:10.36987+00:00
-- url     : https://prove2.me/submissions/c4eea479-55e6-4265-bab1-5a47410dabdc

import Mathlib
import Definitions.hex_bf.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DetJacMatCoordsEqTransitionJacobianDet
import Definitions.hex_4b.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NoCommonZeroCombVal
import Theorems.hex_68.hex_aa.Thm_GlobalTheory_normSq_mul_exp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory.Weight
variable {A B : LB Y} (φ : Weight p σ B) {y : CxPts p σ} {s : B.ι → CxPts p σ → ℂ}
namespace GlobalTheory.Weight
theorem _root_.solution (hs : s ∈ fibSec p σ B) {i : B.ι} (hi : y ∈ ptsIn p σ (B.U i)) :
    φ.nsq s y = ‖s i y‖ ^ 2 * Real.exp (-φ.φ i y) := by
  have hp := mem_pick φ.isLB y
  have e := normSq_mul_exp (gv_ne_zero hp hi) (s i y)
    (φ.φ (pick φ.isLB y) y - Real.log (‖gv p σ B (pick φ.isLB y) i y‖ ^ 2))
  rw [sub_add_cancel] at e
  unfold nsq
  rw [hs.1 _ i y hp hi, φ.trans _ i y hp hi]
  exact e
end GlobalTheory.Weight
