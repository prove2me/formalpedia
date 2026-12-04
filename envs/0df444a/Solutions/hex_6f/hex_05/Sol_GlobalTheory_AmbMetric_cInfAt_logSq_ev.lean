-- Prove2me | solution 1 for GlobalTheory.AmbMetric.cInfAt_logSq_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T20:40:36.012473+00:00
-- url     : https://prove2.me/submissions/b2e8d307-0bf6-4df5-a296-7f126028f6ca

import Mathlib
import Definitions.hex_18.hex_88.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricLoc
import Definitions.hex_59.hex_1a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricPart
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernIntegralEqDegree
import Definitions.hex_53.hex_97.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricConj
import Definitions.hex_83.hex_6f.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_ArakelovSingularities_MetricGlue
import Theorems.hex_91.hex_e2.Thm_GlobalTheory_CxPts_ev_ne_zero
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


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
open GlobalTheory.Points GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier
open scoped ContDiff
open GlobalTheory GlobalTheory.AmbMetric
variable {k : Type} [CommRing k]
variable {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {y : CxPts p σ}
namespace GlobalTheory.AmbMetric
theorem _root_.solution {W : Y.Opens} (u : Γ(Y, W)ˣ) (hy : y ∈ ptsIn p σ W) :
    CInfAt (fun z => Real.log (‖ev p σ W u.val z‖ ^ 2)) y := by
  refine ⟨W, Unit, inferInstance, fun _ => u.val, fun v => Real.log (‖v ()‖ ^ 2), {v | v () ≠ 0}, hy,
    isOpen_ne_fun (continuous_apply ()) continuous_const, ev_ne_zero hy u.isUnit, ?_,
    Filter.EventuallyEq.rfl⟩
  refine ContDiffOn.log ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ ())).contDiffOn ?_
  intro v hv
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
end GlobalTheory.AmbMetric
