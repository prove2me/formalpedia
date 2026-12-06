-- Prove2me | solution 1 for GlobalTheory.FormalPic.fpull_smallPull
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:42:37.66692+00:00
-- url     : https://prove2.me/submissions/f9ba1a47-55a2-4a36-84bd-4a54786b8bda

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_30.hex_4e.Thm_GlobalTheory_FormalPic_FLB_ofPull_comp
import Theorems.hex_77.hex_35.Thm_GlobalTheory_FormalPic_fpull_smallCls
import Theorems.hex_28.hex_57.Thm_GlobalTheory_Vert_smallCls_surj
import Theorems.hex_aa.hex_e3.Thm_GlobalTheory_Vert_smallPull_smallCls
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
namespace GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
end GlobalTheory.FormalPic
end
end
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
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
theorem solution (f : Y ⟶ Y') (c : SmallPic Y') :
    fpull q hq (smallPull f c) = fpull (fun e => q e ≫ f) (fun e => by rw [← Category.assoc, hq]) c := by
  obtain ⟨L, hL, rfl⟩ := smallCls_surj c
  rw [smallPull_smallCls _ _ (pull_isLB hL _), fpull_smallCls, fpull_smallCls]
  exact fcls_eq_iff.2 (FLB.ofPull_comp q hq f hL)
