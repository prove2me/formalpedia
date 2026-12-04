-- Prove2me | solution 1 for GlobalTheory.Weight.locDens_locPot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:01:30.084199+00:00
-- url     : https://prove2.me/submissions/70d277fb-e6b0-43bb-b213-0fc2650bead2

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
import Theorems.hex_0a.hex_87.Thm_GlobalTheory_AnRead_holoOn_iff
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_AnRead_smoothOn_iff
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_9e.hex_5c.Thm_ReciprocityTheory_AnForm_A_hessC_add_re_analytic
import Theorems.hex_7e.hex_f2.Thm_ReciprocityTheory_AnForm_M_hessCGerm
import Theorems.hex_ce.hex_4e.Thm_ReciprocityTheory_AnForm_M_maDens_congr_hessC
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (hA : IsAlgAtlas A) {L : Fin D → LB Y} {χ : ∀ a, Weight p σ (L a)}
    (h : ∀ a, (χ a).IsSmooth R) {j : Fin A.n} {z : Fin D → ℂ} (hz : z ∈ (A.chart j).target)
    {i : ∀ a, (L a).ι} (hi : ∀ a, (A.chart j).symm z ∈ ptsIn p σ ((L a).U (i a))) :
    locDens A (fun a => (χ a).locPot) j z =
      maDens (fun a v => (χ a).φ (i a) ((A.chart j).symm v) / 2) z :=
  maDens_congr_hessC _ _ _ fun a => by
    obtain ⟨W, hW, hx, G, hG, e⟩ := (χ a).exists_half_eq R (mem_pick (χ a).isLB _) (hi a)
    refine (hessCGerm _ _ _ ?_).trans (ReciprocityTheory.AnForm.A.hessC_add_re_analytic _ _ _ ?_
      ((hA.holoOn_iff R hW).2 hG j z ⟨hz, hx⟩))
    · exact eventually_of_mem (((A.chart j).isOpen_inter_preimage_symm hW).mem_nhds ⟨hz, hx⟩)
        fun w hw => e _ hw.2
    · exact ((((hA.smoothOn_iff R (isOpen_ptsIn _)).2 (h a (i a)) j).contDiffAt
        (((A.chart j).isOpen_inter_preimage_symm (isOpen_ptsIn _)).mem_nhds ⟨hz, hi a⟩)).of_le
        (WithTop.coe_le_coe.2 le_top)).div_const 2
end GlobalTheory.Weight
