-- Prove2me | solution 1 for GlobalTheory.Weight.IsSmooth.leviV_eq_locPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:27:45.571565+00:00
-- url     : https://prove2.me/submissions/49425a8a-1045-4918-bc7f-26beab690a21

import Mathlib
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_d1.hex_6e.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AtlasIndep
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_fe.hex_b9.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_DerivDerivNonposOfIsLocalMax
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Theorems.hex_fd.hex_53.Thm_GlobalTheory_FinChart_levi_half
import Theorems.hex_0f.hex_0d.Thm_GlobalTheory_AlgChart_leviV_re_eq
import Theorems.hex_f5.hex_b8.Thm_GlobalTheory_AlgChart_exists_levi_eq
import Theorems.hex_b1.hex_d8.Thm_GlobalTheory_Weight_IsSmooth_exists_levi_eq
import Theorems.hex_ba.hex_84.Thm_GlobalTheory_Weight_IsSmooth_leviV_re_eq
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_dd.hex_d8.Thm_ReciprocityTheory_L2DbarEstimates_Y_LocalMaximumSecondDerivative_leviV_re_eq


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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic
open scoped ContDiff
open GlobalTheory
open CxPts
open FinChart
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {σ : k →+* ℂ} {D : ℕ}
open GlobalTheory.Weight
open AnRead
variable {R : AnRead p σ D} {A : FinHolAtlas D (CxPts p σ)} {B B' : LB Y}
variable {φ : Weight p σ B}
namespace GlobalTheory.Weight
namespace IsSmooth
theorem _root_.solution (h : φ.IsSmooth R) (hA : IsAlgAtlas A) {i : B.ι}
    {c : AlgChart p σ D} {y : CxPts p σ} (hy : y ∈ c.e.source ∩ ptsIn p σ (B.U i)) (ξ : Fin D → ℂ) :
    ∃ j, ∃ z ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' φ.locPot.U y, ∃ w, (ξ ≠ 0 → w ≠ 0) ∧
      (leviV D (fun v => (φ.φ i (c.e.symm v) : ℂ)) (c.e y) ξ).re =
        2 * levi (φ.locPot.φ y ∘ (A.chart j).symm) z w := by
  obtain ⟨j, hj⟩ := A.cover y
  obtain ⟨c', hc'⟩ := hA j
  rw [hc'] at hj
  obtain ⟨w, hw, e⟩ := h.exists_levi_eq c c' hy.1 hj hy.2 (mem_pick φ.isLB y) ξ
  refine ⟨j, c'.finChart y, by rw [hc']; exact mem_over c'.e hj (φ.locPot.mem_U y), w, hw, ?_⟩
  rw [h.leviV_re_eq _ hy.1 hy.2, e, hc']
  exact ((congrArg (2 * ·) (levi_half _ _ w)).trans (mul_div_cancel₀ _ two_ne_zero)).symm
end IsSmooth
end GlobalTheory.Weight
