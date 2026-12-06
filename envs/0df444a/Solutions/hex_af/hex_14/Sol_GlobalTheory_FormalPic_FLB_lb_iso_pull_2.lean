-- Prove2me | solution 2 for GlobalTheory.FormalPic.FLB.lb_iso_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:59.78266+00:00
-- url     : https://prove2.me/submissions/d0f8ecf0-bcaa-4261-b568-de4149693e07

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_ef.hex_90.Thm_GlobalTheory_FormalPic_FLB_gm_g
import Theorems.hex_8d.hex_80.Thm_GlobalTheory_PolBaseChange_lbIso_refl
import Theorems.hex_6c.hex_b3.Thm_GlobalTheory_lbIso_refl
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull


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
namespace GlobalTheory.FormalPic.FLB
theorem _root_.solution (L : FLB i) (e : ℕ) : LBIso (L.lb e) ((L.lb (e + 1)).pull (i e)) :=
  LBIso.chartPull (A := L.lb (e + 1)) (B := L.lb (e + 1)) (h := i e) ⟨fun a => a, fun a => (L.U_eq e a).le, fun _ _ _ ha hb => L.gm_g ⟨ha, hb⟩⟩
    (Geo.Tor.chartPullPull _ _ _ rfl) (PolBaseChange.lbIso_refl (L.isLB (e + 1)))
end GlobalTheory.FormalPic.FLB
