-- Prove2me | solution 1 for GlobalTheory.ArInt.Model.isGeoFun_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:56:14.06356+00:00
-- url     : https://prove2.me/submissions/d33ec667-9867-4686-a764-2489387c1015

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Theorems.hex_00.hex_0e.Thm_GlobalTheory_ArInt_Model_eq_zero_of_pow
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
namespace GlobalTheory.ArInt.Model
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {D : ℕ}
    {ι : Type} [Fintype ι] {L : ι → HermLB p} {Φ Φ' : MvPolynomial ι ℝ →ₗ[ℝ] ℝ} (h : IsGeoFun L D Φ) (h' : IsGeoFun L D Φ') :
    Φ = Φ' :=
  sub_eq_zero.1 (eq_zero_of_pow D _ (fun n => sub_eq_zero.2 ((h.1 n).trans (h'.1 n).symm))
    fun P e he hP => sub_eq_zero.2 ((h.2 P e he hP).trans (h'.2 P e he hP).symm))
end GlobalTheory.ArInt.Model
