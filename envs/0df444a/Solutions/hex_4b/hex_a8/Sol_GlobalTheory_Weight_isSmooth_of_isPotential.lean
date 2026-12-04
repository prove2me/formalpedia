-- Prove2me | solution 1 for GlobalTheory.Weight.isSmooth_of_isPotential
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:13.09082+00:00
-- url     : https://prove2.me/submissions/042b9906-9c0d-46b4-b570-d95d20ac9d3a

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
import Theorems.hex_6f.hex_6c.Thm_GlobalTheory_AnRead_smoothOn_iff
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution (hA : IsAlgAtlas A) (h : IsPotential A φ.locPot) :
    φ.IsSmooth R := fun i =>
  smoothOn_of_cover (T := φ.locPot.U) φ.locPot.isOpen_U (fun y _ => ⟨y, φ.locPot.mem_U y⟩) fun x =>
    SmoothOn.congr (f := fun y => 2 * φ.locPot.φ x y +
        Real.log (‖gv p σ B i (pick φ.isLB x) y‖ ^ 2))
      (fun c => (contDiffOn_const.mul (((hA.smoothOn_iff R (isOpen_ptsIn _)).1 (h.1 x)).mono
        inter_subset_right c)).add ((holoOn_ev_of_subset _ fun _ => mem_ptsIn_inf.2).smoothOn_log
          ((isOpen_ptsIn _).inter (isOpen_ptsIn _)) (fun _ hy => gv_ne_zero hy.1 hy.2) c))
      fun y hy => by
        rw [locPot_φ, φ.trans i _ y hy.1 hy.2]
        ring
end GlobalTheory.Weight
