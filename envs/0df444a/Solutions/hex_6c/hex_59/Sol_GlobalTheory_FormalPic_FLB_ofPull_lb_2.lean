-- Prove2me | solution 2 for GlobalTheory.FormalPic.FLB.ofPull_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:54:41.584498+00:00
-- url     : https://prove2.me/submissions/1565092e-3005-43f9-84f1-3863961f42e0

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
open GlobalTheory.FormalPic.FLB
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
theorem solution (L : LB Y) (hL : L.IsLB) (e : ℕ) : (ofPull q hq L hL).lb e = L.pull (q e) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
