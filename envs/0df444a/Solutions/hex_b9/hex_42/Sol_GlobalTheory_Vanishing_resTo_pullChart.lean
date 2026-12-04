-- Prove2me | solution 1 for GlobalTheory.Vanishing.resTo_pullChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:13.483525+00:00
-- url     : https://prove2.me/submissions/4f59f40e-4063-4b79-95f0-805e7b2ac303

import Mathlib
import Definitions.hex_ab.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiRegularAlongOfEtale
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_48.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishesToPullChartIffOfFlat
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_da.hex_53.Thm_GlobalTheory_Vanishing_VanishesTo_pullChart
import Theorems.hex_b8.hex_e3.Thm_GlobalTheory_Vanishing_germ_pullChart
import Theorems.hex_d6.hex_b5.Thm_GlobalTheory_Vanishing_germ_resTo
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_f5.hex_4a.Thm_ReciprocityTheory_AnForm_R_ds_stalkId_eq_map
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
open GlobalTheory GlobalTheory.Vanishing
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX isPushout_sections)
open ReciprocityTheory.AnForm.R (ds_stalkId_eq_map)
open ReciprocityTheory.AnForm.R.FinalTheorems (stalkId)
open GlobalTheory.LB GlobalTheory.CechPic GlobalTheory.TangentOrigin
open GlobalTheory.Adelic (cutIdeal)
open H0
variable {k k' : Type} [CommRing k] [CommRing k'] {Y Y' T : Scheme.{0}} {φ : Y' ⟶ Y}
variable {S S' : Scheme.{0}} {u : S ⟶ Y} {u' : S' ⟶ Y'} {ψ : S' ⟶ S}
variable {B : LB Y} {B' : LB Y'}
variable {p : Y ⟶ Sp k} {p' : Y' ⟶ Sp k'} {σ : k →+* k'} {O : Y.Opens} {W : Y'.Opens}
  {I : Y.IdealSheafData} {I' : Y'.IdealSheafData} {ψ : I'.subscheme ⟶ I.subscheme}
namespace GlobalTheory.Vanishing
theorem _root_.solution (a : ChartPull B' B φ) (w : φ ≫ p = p' ≫ spMap σ)
    (hψ : ψ ≫ I.subschemeι = I'.subschemeι ≫ φ) (h : W ≤ φ ⁻¹ᵁ O) (hO : SuppIn O I)
    (hW : SuppIn W I') (f : H0 p B O) :
    resTo hW (pullChart a w h f) = pullOn a w hψ (resTo hO f) :=
  LB.sec_ext fun j => fun_ext_ger fun z hz => by
    change germ j z (Opens.mem_top z) hz.2 _ = germ j z (Opens.mem_top z) hz.2 _
    rw [germ_resTo, germ_pullChart, germ_pullOn]
    refine Eq.trans ?_ (congrArg (ψ.stalkMap z).hom (germ_resTo hO (fun _ => a.idx (j PUnit.unit))
      (ψ z) ((chartPullOn a hψ).le j hz.2) f)).symm
    exact (stalkMap_square hψ z _ _ (f.loc (a.idx (j PUnit.unit)))).symm
end GlobalTheory.Vanishing
