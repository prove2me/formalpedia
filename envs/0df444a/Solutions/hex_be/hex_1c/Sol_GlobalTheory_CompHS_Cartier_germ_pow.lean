-- Prove2me | solution 1 for GlobalTheory.CompHS.Cartier.germ_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:06:01.713298+00:00
-- url     : https://prove2.me/submissions/82d446ab-1a59-4a0e-b34d-6a8dc9dbf1cd

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsoOverOfIsOpenImmersion
import Theorems.hex_d8.hex_de.Thm_GlobalTheory_CompHS_ger_secToPow
import Theorems.hex_82.hex_94.Thm_GlobalTheory_Adelic_mem_support_cutIdeal
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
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
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.Vanishing.H0
open GlobalTheory.Adelic (cutIdeal mem_support_cutIdeal)
variable {k : Type} [CommRing k] {Y T : Scheme.{0}}
variable {p : Y ⟶ Sp k} {B : LB Y} (hB : B.IsLB)
open GlobalTheory.CompHS.Cartier
variable {I : Y.IdealSheafData} (Δ : Cartier I)
namespace GlobalTheory.CompHS.Cartier
theorem _root_.solution (p : Y ⟶ Sp k) {O : Y.Opens} (n : ℕ) (i : Δ.P.ι) (y : Y) (hy : y ∈ O) (hi : y ∈ Δ.P.U i)
    (h : y ∈ (lbZPow Δ.P n).U fun _ => i) :
    germ (fun _ => i) y hy h (H0.ofSec p O (Δ.pow n)) = ger y hi (Δ.t.f i) ^ n := by
  have e := germ_ofSec (p := p) (O := O) (B := lbZPow Δ.P n) (fun _ => i) y hy h (Δ.pow n)
  exact e.trans (ger_secToPow Δ.t n i y hi h)
end GlobalTheory.CompHS.Cartier
