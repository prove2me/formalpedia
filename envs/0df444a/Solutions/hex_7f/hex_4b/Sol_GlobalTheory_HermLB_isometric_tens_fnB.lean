-- Prove2me | solution 1 for GlobalTheory.HermLB.isometric_tens_fnB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:14:29.374528+00:00
-- url     : https://prove2.me/submissions/daef2c9e-454c-4047-a775-31e93d95a257

import Mathlib
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_9e.hex_6e.Thm_GlobalTheory_Published_ArMix_fnB
import Theorems.hex_71.hex_0b.Thm_GlobalTheory_Weight_IsConj_tens
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.Points GlobalTheory.ChartGlue
open GlobalTheory
variable {k : Type} [CommRing k] {X Y : Scheme.{0}} {p : X ⟶ Sp k} {q : Y ⟶ Sp k} {σ : k →+* ℂ}
open GlobalTheory.HermLB
variable {L M N L' M' : HermLB p}
variable (L M N)
namespace GlobalTheory.HermLB
theorem _root_.solution (u : ∀ σ : k →+* ℂ, CxPts p σ → ℝ) (hu : ∀ σ y, CInfAt (u σ) y)
    (hc : ∀ σ σ', (Weight.ofFun (u σ)).IsConj (Weight.ofFun (u σ'))) :
    (M.tens (fnB u hu hc)).Isometric (M.raise u hu hc) :=
  isometric_of_chart (fun c => c.1) (fun _ _ h => h.1)
    (fun x c c' h h' => (gm_tens M.B (LB.triv X) (𝟙 X) x c c' h h').trans
      ((congrArg (_ * ·) (map_one _)).trans (mul_one _)))
    fun _ _ _ _ => rfl
end GlobalTheory.HermLB
