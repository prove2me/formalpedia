-- Prove2me | solution 1 for GlobalTheory.Weight.IsSmooth.leviV_re_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:17:20.651339+00:00
-- url     : https://prove2.me/submissions/e6f1ff59-48ff-42fa-bee4-1799c83dad01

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
import Theorems.hex_0f.hex_0d.Thm_GlobalTheory_AlgChart_leviV_re_eq
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (h : φ.IsSmooth R) (c : AlgChart p σ D) {i : B.ι} {y : CxPts p σ}
    (hy : y ∈ c.e.source) (hi : y ∈ ptsIn p σ (B.U i)) (ξ : Fin D → ℂ) :
    (leviV D (fun v => (φ.φ i (c.e.symm v) : ℂ)) (c.e y) ξ).re =
      levi (φ.φ i ∘ c.finChart.symm) (c.finChart y) ξ :=
  c.leviV_re_eq ((((h i).chart (isOpen_ptsIn _) c).contDiffAt ((isOpen_over _
    (isOpen_ptsIn _)).mem_nhds (mem_over c.e hy hi))).of_le (WithTop.coe_le_coe.2 le_top)) ξ
end IsSmooth
end GlobalTheory.Weight
